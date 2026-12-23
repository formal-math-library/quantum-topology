import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Lemmas.SharedLemmasB.ClosedGenerators
import Canon.Lemmas.Links3.Proofs.Bordism.Equivalence
import Canon.Lemmas.Links3.Proofs.Manifold.BordismMorse

/-!
# The disc and the reversed pair of pants

`Canon.TQFT.discFromHom` and `Canon.TQFT.pantsComulHom` are the classes, in the category of
bordisms, of the disc into the circle and of the pair of pants from one circle to two, given by
explicit regions of the plane.  `BordismB.disc` and `OpenClosedBordism.copants` are given by other
regions.  They are the same surfaces, with the same orientations and the same boundary
parametrisations: both carry a Morse function with one critical point, and a connected bordism with
such a function is determined by its ends.

## Main results

* `homMk_eq_discFromHom_iff`: the bordisms in the class `Canon.TQFT.discFromHom` are those which
  are the same surface as `BordismB.disc`.
* `exists_diffeomorph_discFrom`: in particular `Canon.TQFT.discFrom` is.
* `homMk_eq_pantsComulHom_iff`: the bordisms in the class `Canon.TQFT.pantsComulHom` are those
  which are the same surface as `OpenClosedBordism.copants`.
-/

open CategoryTheory Manifold MonoidalCategory Set
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold IsMorseOn criticalSet)

noncomputable section

namespace Published3.Links.DiscPants

open OrientedBordism (official ofOfficial ofOfficialDiffeomorph)

variable {M N : ClosedOrientedManifold 1}

/-- A Morse function normalised along the collars, with values in `[0, 1]` and at most one critical
point, is an adapted Morse function. -/
theorem isAdaptedMorseFunction {W : BordismB M N} {F : W.carrier → ℝ} (h : IsMorseOn W F 0 1)
    (h1 : (criticalSet W F).Subsingleton) :
    Canon.IsAdaptedMorseFunction (𝓡∂ 2) F (W.inCollar '' {p | p.1.1 0 = 0})
      (W.outCollar '' {p | p.1.1 0 = 0}) where
  isMorse := ⟨h.contMDiff, fun x hx =>
    (BordismMorse.isNondegenerateCriticalPoint_iff ((h.contMDiff x).of_le (by norm_cast))).2
      (h.nondegenerate x hx)⟩
  mem_Icc := h.apply_mem_Icc
  preimage_zero := Subset.antisymm (fun _ hx => h.mem_image_inCollar_of_apply_eq hx)
    (image_subset_iff.2 fun _ hp => h.apply_inCollar_of_eq_zero hp)
  preimage_one := Subset.antisymm (fun _ hx => h.mem_image_outCollar_of_apply_eq hx)
    (image_subset_iff.2 fun _ hp => h.apply_outCollar_of_eq_zero hp)
  boundary_eq := W.boundary_eq
  finite_criticalPoints := h1.finite
  injOn_criticalPoints := h1.injOn F
  criticalValue_mem_Ioo hx := h.mem_Ioo _ (h.not_mem_boundary_of_mem_criticalSet hx)

/-- A bordism with such a function is elementary. -/
theorem isElementary_ofOfficial {W : BordismB M N} {F : W.carrier → ℝ} (h : IsMorseOn W F 0 1)
    (h1 : (criticalSet W F).Subsingleton) : (ofOfficial W).IsElementary := by
  have he {A : Type} (c : EuclideanHalfSpace 1 × A → W.carrier) :
      (ofOfficialDiffeomorph W).symm ⁻¹' (c '' {p | p.1.1 0 = 0}) =
        range fun x => ofOfficialDiffeomorph W (c (0, x)) := by
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ht, hy⟩
      have h0 : t = 0 := Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact ht)
      exact ⟨x, (congrArg _ (h0 ▸ hy)).trans (Diffeomorph.apply_symm_apply _ y)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(0, x), rfl, ((ofOfficialDiffeomorph W).symm_apply_apply _).symm⟩
  have h2 := (isAdaptedMorseFunction h h1).comp_diffeomorph (ofOfficialDiffeomorph W).symm
  rw [he, he] at h2
  exact ⟨_, h2, fun x hx y hy => (ofOfficialDiffeomorph W).symm.injective
    (h1 ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hx)
      ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hy))⟩

/-- **Connected surfaces with one critical point.**  Let the bordism `W` be connected, with a Morse
function as above, and let `o` and `s` be the orientations of its ends.  The `Canon.Bordism`s with
these ends which are the same surface as `W`, with the same boundary parametrisations, form the
equivalence class of a connected elementary one. -/
theorem exists_isElementary (W : BordismB M N) [ConnectedSpace W.carrier] {F : W.carrier → ℝ}
    (h : IsMorseOn W F 0 1) (h1 : (criticalSet W F).Subsingleton)
    {o : Canon.ManifoldOrientation (𝓡 1) M.carrier} (ho : o = M.orientation.toOther)
    {s : Canon.ManifoldOrientation (𝓡 1) N.carrier} (hs : s = N.orientation.toOther) :
    ∃ V₀ : Canon.Bordism ⟨M.carrier, o⟩ ⟨N.carrier, s⟩, ConnectedSpace V₀.carrier ∧
      V₀.IsElementary ∧ ∀ V : Canon.Bordism ⟨M.carrier, o⟩ ⟨N.carrier, s⟩, V.IsEquivalent V₀ ↔
        ∃ ψ : (official V).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W.carrier,
          (official V).orientation.Preserves W.orientation ψ ∧
          (∀ x, ψ ((official V).inCollar (halfLineMk 0, x)) = W.inCollar (halfLineMk 0, x)) ∧
          ∀ y, ψ ((official V).outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) := by
  subst ho hs
  refine ⟨ofOfficial W, (ofOfficialDiffeomorph W).surjective.connectedSpace
    (ofOfficialDiffeomorph W).continuous, isElementary_ofOfficial h h1, fun V => ?_⟩
  have h2 := OrientedBordism.equiv_official_ofOfficial W
  exact (OrientedBordism.isEquivalent_iff_equiv V (ofOfficial W)).trans
    (Iff.trans ⟨fun h => h.trans h2.symm, fun h => h.trans h2⟩ BordismB.equiv_iff_exists_boundary)

/-- The counterclockwise orientations of the circle agree. -/
theorem circleOrientation_eq :
    Canon.TQFT.circle.orientation = BordismB.circle.orientation.toOther :=
  Surface.toOther_circleOrientation.symm

/-- **The disc into the circle.**  A bordism from the empty manifold to the circle represents
`Canon.TQFT.discFromHom` exactly when it is the same oriented surface as `BordismB.disc`, with the
same boundary parametrisation. -/
theorem homMk_eq_discFromHom_iff (V : Canon.Bordism (.empty 1) Canon.TQFT.circle) :
    Canon.Bord.homMk (X := ⟨.empty 1⟩) (Y := Canon.Bord.circle) V = Canon.TQFT.discFromHom ↔
      ∃ ψ : (official V).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ BordismB.disc.carrier,
        (official V).orientation.Preserves BordismB.disc.orientation ψ ∧
          ∀ z : Circle, ψ ((official V).outCollar (halfLineMk 0, z)) =
            BordismB.disc.outCollar (halfLineMk 0, z) := by
  have := BordismB.connectedSpace_disc
  obtain ⟨F, p, hF, hp, -⟩ := BordismB.exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  obtain ⟨V₀, hc, he, h⟩ := exists_isElementary BordismB.disc hF
    (hp ▸ subsingleton_singleton) (o := (Canon.ClosedOrientedManifold.empty 1).orientation) rfl
    circleOrientation_eq
  have h0 : Canon.Bord.homMk (X := ⟨.empty 1⟩) (Y := Canon.Bord.circle) V₀ =
      Canon.TQFT.discFromHom :=
    Canon.TQFT.IsElementaryConnected.eq_discFromHom Canon.TQFT.isModelHom_of_oneCriticalPoint
      ⟨V₀, hc, he, rfl⟩
  rw [← h0]
  refine Canon.Bord.homMk_eq_iff.trans ((h V).trans
    (exists_congr fun ψ => and_congr_right fun _ => and_iff_right fun x => ?_))
  exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x

/-- `Canon.TQFT.discFrom` is the same oriented surface as `BordismB.disc`, with the same boundary
parametrisation. -/
theorem exists_diffeomorph_discFrom :
    ∃ ψ : (official Canon.TQFT.discFrom).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ BordismB.disc.carrier,
      (official Canon.TQFT.discFrom).orientation.Preserves BordismB.disc.orientation ψ ∧
        ∀ z : Circle, ψ ((official Canon.TQFT.discFrom).outCollar (halfLineMk 0, z)) =
          BordismB.disc.outCollar (halfLineMk 0, z) :=
  (homMk_eq_discFromHom_iff Canon.TQFT.discFrom).1 rfl

/-- **The pair of pants from one circle to two.**  A bordism from one circle to two circles
represents `Canon.TQFT.pantsComulHom` exactly when it is the same oriented surface as
`OpenClosedBordism.copants`, with the same boundary parametrisations. -/
theorem homMk_eq_pantsComulHom_iff
    (V : Canon.Bordism Canon.TQFT.circle (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle)) :
    Canon.Bord.homMk (X := Canon.Bord.circle) (Y := Canon.Bord.circle ⊗ Canon.Bord.circle) V =
        Canon.TQFT.pantsComulHom ↔
      SharedLemmasB.IsSameSurface (official V) OpenClosedBordism.copants SharedLemmasB.circlePoint
        (Sum.map SharedLemmasB.circlePoint SharedLemmasB.circlePoint) := by
  have : ConnectedSpace BordismB.copants.carrier := BordismB.connectedSpace_pants
  obtain ⟨F, p, hF, hp, -⟩ := BordismB.exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  obtain ⟨V₀, hc, he, h⟩ := exists_isElementary BordismB.copants hF
    (hp ▸ subsingleton_singleton) circleOrientation_eq
    (s := (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle).orientation)
    ((congrArg₂ Canon.ManifoldOrientation.sum circleOrientation_eq circleOrientation_eq).trans
      (ClosedOrientedManifold.toOther_sum_orientation BordismB.circle BordismB.circle).symm)
  have h0 : Canon.Bord.homMk (X := Canon.Bord.circle)
      (Y := Canon.Bord.circle ⊗ Canon.Bord.circle) V₀ = Canon.TQFT.pantsComulHom :=
    Canon.TQFT.IsElementaryConnected.eq_pantsComulHom Canon.TQFT.isModelHom_of_oneCriticalPoint
      ⟨V₀, hc, he, rfl⟩
  rw [← h0]
  refine Canon.Bord.homMk_eq_iff.trans ((h V).trans ?_)
  obtain ⟨κ, hκ, hi, ho⟩ := SharedLemmasB.isSameSurface_copants
  constructor
  · rintro ⟨ψ, hψ, hin, hout⟩
    exact ⟨ψ.trans κ, hψ.diffeomorph_trans hκ, fun x => (congrArg κ (hin x)).trans (hi x),
      fun y => (congrArg κ (hout y)).trans (ho y)⟩
  · rintro ⟨ψ, hψ, hin, hout⟩
    exact ⟨ψ.trans κ.symm, hψ.diffeomorph_trans hκ.diffeomorph_symm,
      fun x => κ.injective ((κ.apply_symm_apply _).trans ((hin x).trans (hi x).symm)),
      fun y => κ.injective ((κ.apply_symm_apply _).trans ((hout y).trans (ho y).symm))⟩

end Published3.Links.DiscPants
