/-
The map of the cylinder onto the cobordism back from a cut surface.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism
import Canon.Lemmas.Manifold.CircleExp

/-!
# The map of the cylinder onto the cobordism back from a cut surface

The cobordism back from a cut surface is covered by the cylinder over it.  Between the ends the
covering map is a local diffeomorphism, and on top the two sides of an identified disc form a local
diffeomorphism as well.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.IsCobordism.isLocalDiffeomorphAt`.
* `FurtherTheory.FRSGluing.CutPieces.IsCobordism.isLocalDiffeomorphAt_across`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set Function
open DefectTQFT.FRS (side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}

namespace CutPieces.IsCobordism

variable {K : CutPieces (M := E.surface) f ε Γ.surface} {N : DecoratedCobordism Γ E}
  {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier} (h : K.IsCobordism N proj)
include h

/-- Below the top nothing is identified. -/
theorem eq_of_lt_one {a b : Icc (0 : ℝ) 1 × Γ.surface.carrier} (ha : (a.1 : ℝ) < 1)
    (e : proj a = proj b) : a = b :=
  ((h.eq_iff a b).1 e).resolve_right fun hab => ha.ne hab.1

/-- Between the ends the map of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {a : Icc (0 : ℝ) 1 × Γ.surface.carrier}
    (ha : (a.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ proj a := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
    (((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).eventually_mem
      (show ((a.1 : Icc (0 : ℝ) 1) : ℝ) < 1 from ha.2)).mono fun y hy =>
        (h.oriented y fun hy1 => absurd hy1 (ne_of_lt hy)).1)
    (h.oriented a fun h1 => absurd h1 ha.2.ne).2.bijective_mfderiv
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : a ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary (Icc (0 : ℝ) 1 × Γ.surface.carrier) := hb
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc] at hb'
  rcases hb'.1 with h0 | h1
  · exact ha.1.ne' (congrArg Subtype.val h0)
  · exact ha.2.ne (congrArg Subtype.val h1)

/-- At heights between the ends the map of the cylinder is smooth in parameters. -/
theorem contMDiffAt_comp {φ : ℝ × S2 → ℝ} {ψ : ℝ × S2 → Γ.surface.carrier} {a : ℝ × S2}
    (hφ : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ φ a)
    (hψ : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ ψ a) (ha : φ a ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun b => proj (projIcc (0 : ℝ) 1 zero_le_one (φ b), ψ b)) a := by
  have h1 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (φ a) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).contMDiffAt (Icc_mem_nhds ha.1 ha.2)
  refine ContMDiffAt.comp a (h.isLocalDiffeomorphAt
    (a := (projIcc (0 : ℝ) 1 zero_le_one (φ a), ψ a)) ?_).contMDiffAt ((h1.comp a hφ).prodMk hψ)
  rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ha)]

/-- **The two sides of an identified disc form a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_across (i : ι) {u : S2} (hu : 0 < height u) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun a : ℝ × S2 => proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|),
        if a.1 < 0 then K.cap i false (mirror a.2) else K.cap i true a.2)) (0, u) := by
  set g := fun a : ℝ × S2 => proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|),
    if a.1 < 0 then K.cap i false (mirror a.2) else K.cap i true a.2) with hg
  have hcap : ∀ {v : S2}, 0 < height v → ContMDiffAt (𝓡 2) (𝓡 2) ∞ (K.cap i true) v := fun hv =>
    (K.cap_oriented i true _ (mem_polarCap_of_nonneg K.width.1 (by simpa [side] using hv.le))).1
  have hcap' : ∀ {v : S2}, 0 < height v →
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun w => K.cap i false (mirror w)) v := fun {v} hv =>
    ContMDiffAt.comp v (K.cap_oriented i false (mirror v)
      (mem_polarCap_of_nonneg K.width.1 (by simpa [side] using hv.le))).1 (contMDiff_mirror v)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_lt continuous_const (continuous_height.comp continuous_snd)).mem_nhds
      (show 0 < height ((0 : ℝ), u).2 from hu), (isOpen_lt (continuous_abs.comp continuous_fst)
        continuous_const).mem_nhds (show |((0 : ℝ), u).1| < 1 by simp)] with a ha ha1
    obtain ⟨x, v⟩ := a
    have hv : 0 < height v := ha
    obtain ⟨hx1, hx2⟩ := abs_lt.1 (show |x| < 1 from ha1)
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (h.contMDiffAt_comp (φ := fun a => 1 + a.1)
        (ψ := fun a => K.cap i false (mirror a.2)) (contMDiffAt_const.add contMDiffAt_fst)
        (ContMDiffAt.comp (x, v) (g := fun w => K.cap i false (mirror w)) (hcap' hv)
          contMDiffAt_snd)
        ⟨by linarith, by linarith⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((x, v) : ℝ × S2).1 < 0 from hx)] with a ha
      have ha' : a.1 < 0 := ha
      simp only [hg, abs_of_neg ha', if_pos ha', sub_neg_eq_add]
    · exact h.across i v hv
    · refine (h.contMDiffAt_comp (φ := fun a => 1 - a.1)
        (ψ := fun a => K.cap i true a.2) (contMDiffAt_const.sub contMDiffAt_fst)
        (ContMDiffAt.comp (x, v) (hcap hv) contMDiffAt_snd)
        ⟨by linarith, by linarith⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0 < ((x, v) : ℝ × S2).1 from hx)] with a ha
      have ha' : 0 < a.1 := ha
      simp only [hg, abs_of_pos ha', if_neg (not_lt.2 ha'.le)]
  · -- on one side it is the cylinder
    set j := fun p : EuclideanHalfSpace 1 × S2 => (collarProfile (halfLineCoord p.1), p.2) with hj
    have hgj : g ∘ j = proj ∘ cylinderOutCollar Γ.surface.carrier ∘
        Prod.map id (K.cap i true) := by
      funext p
      have hp := collarProfile_nonneg (halfLineCoord_nonneg p.1)
      simp [hg, hj, cylinderOutCollar, abs_of_nonneg hp, not_lt.2 hp]
    have hjd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) j (halfLineMk 0, u) := by
      have h1 : ContDiffAt ℝ ∞ collarProfile (halfLineCoord (halfLineMk 0)) :=
        contDiffOn_collarProfile.contDiffAt (Ioi_mem_nhds (by simp))
      exact ((h1.contMDiffAt.comp (halfLineMk 0, u) (f := fun p : EuclideanHalfSpace 1 × S2 =>
        halfLineCoord p.1) ((contMDiff_halfLineCoord.comp contMDiff_fst) _)).prodMk
          contMDiffAt_snd).mdifferentiableAt (by simp)
    have hj0 : j (halfLineMk 0, u) = (0, u) := by simp [hj, collarProfile_zero]
    have hgd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) g (j (halfLineMk 0, u)) := by
      rw [hj0]
      exact (h.across i u hu).mdifferentiableAt (by simp)
    have hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (cylinderOutCollar Γ.surface.carrier ∘ Prod.map id (K.cap i true)) (halfLineMk 0, u) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _).prodMap
        (K.isLocalDiffeomorphAt_cap (mem_polarCap_of_nonneg K.width.1
          (by simpa [side] using hu.le)))).comp _ _ (isLocalDiffeomorph_cylinderOutCollar _)
    have htop : (cylinderOutCollar Γ.surface.carrier ∘ Prod.map id (K.cap i true))
        (halfLineMk 0, u) = (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true u) := by
      simp [cylinderOutCollar, collarProfile_zero]
    have hp := h.oriented (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true u)
      fun _ i' b v hv e => hu.ne' ((K.cap_injective i i' true b u 
        (mem_polarCap_of_nonneg K.width.1 (by simpa [side] using hu.le)) v
        (mem_polarCap_of_nonneg K.width.1 (by simp [hv])) e).2.2 ▸ hv)
    rw [← htop] at hp
    have hs : Surjective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (g ∘ j) (halfLineMk 0, u)) := by
      rw [hgj, mfderiv_comp (halfLineMk 0, u) (hp.1.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))]
      exact hp.2.bijective_mfderiv.surjective.comp
        (hc.mfderivToContinuousLinearEquiv (by simp)).surjective
    rw [mfderiv_comp (halfLineMk 0, u) hgd hjd, hj0] at hs
    have hs' : Surjective (mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) g (0, u)) :=
      Surjective.of_comp hs
    have hr : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by simp
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
      (f := (show ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) g (0, u)).toLinearMap)).2 hs', hs'⟩

end CutPieces.IsCobordism

end FurtherTheory.FRSGluing

end
