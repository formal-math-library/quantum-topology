/-
Handlebodies, labels and guards under diffeomorphisms between the surfaces of two diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.StructurePairings
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.StabilisedPairs

/-!
# Handlebodies and labels on two surfaces

A diffeomorphism between the surfaces of two diagrams carries circles that read a handlebody to
such circles, and it carries labels, guards and pairings with classes, whatever the order and the
parameters of the circles.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsReadBy.of_carried`: circles of a handlebody.
* `FurtherProofs.FloerNaturality.HasLabel.of_carried`: labels.
* `FurtherProofs.FloerNaturality.AreGuarded.of_carried`: guards.
* `FurtherProofs.FloerNaturality.IsClassPairing.of_carried`: pairings.
-/

open FurtherProofs.DInvariant
open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.MirrorDegree FloerTheory.AbsoluteGrading Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {D E : PointedDiagram} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} {m : Fin D.k}
  {m' : Fin E.k}

/-- The images of disjoint circles are those of another family in another order. -/
theorem exists_equiv_of_carried {a : CircleFamily D} {a' : CircleFamily E}
    (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily E a')
    (h : (range fun i => range (Φ ∘ a i)) = range (range ∘ a')) :
    ∃ σ : Fin E.d ≃ Fin D.d, ∀ i, range (a' i) = range (Φ ∘ a (σ i)) :=
  IsConjugateDiagram.exists_equiv_of_range_eq (fun i j hij => by
    have h1 := (disjoint_image_iff Φ.injective).2 (ha.disjoint hij)
    rwa [← range_comp, ← range_comp] at h1) (fun i j hij => ha'.disjoint hij)
    (fun _ => range_nonempty _) (fun _ => range_nonempty _) h.symm

variable {F : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **Circles that read a handlebody** are carried to such circles. -/
theorem Body.IsReadBy.of_carried {V : Body F} {a : CircleFamily D} {a' : CircleFamily E}
    (hde : ∀ x, e (Φ x) = d x) (h : V.IsReadBy d a) {σ : Fin E.d ≃ Fin D.d}
    (hσ : ∀ i, range (a' i) = range (Φ ∘ a (σ i))) : V.IsReadBy e a' := by
  obtain ⟨c, hc, hr⟩ := h
  refine hc.isReadBy σ fun i => (hr (σ i)).trans ?_
  rw [hσ, ← range_comp, ← range_comp]
  exact congrArg range (funext fun t => (hde _).symm)

/-- **Labels** are carried along. -/
theorem HasLabel.of_carried (hΦ : IsOrientationPreservingOn Φ univ) (hk : D.k = 1) (hk' : E.k = 1)
    (hw : Φ (D.w m) = E.w m') {κ : H1 E.Surface} {a b : CircleFamily D} {a' b' : CircleFamily E}
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hab : CurveFamily.Crosses a b)
    (ha' : IsDiagramFamily E a') (hb' : IsDiagramFamily E b')
    (h₁ : (range fun i => range (Φ ∘ a i)) = range (range ∘ a'))
    (h₂ : (range fun i => range (Φ ∘ b i)) = range (range ∘ b'))
    {x : SymmetricProductSpace D.Surface D.d} {y : SymmetricProductSpace E.Surface E.d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hy : Carries Φ x y)
    (h : HasLabel (pullback (Φ.toHomeomorph : C(D.Surface, E.Surface)) κ) a b (D.w m) x) :
    HasLabel κ a' b' (E.w m') y := by
  have := E.isOfType.compactSpace
  have : Nonempty E.Surface := ⟨E.w m'⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_of_carried ha ha' h₁
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_carried hb hb' h₂
  obtain ⟨p, τ, rfl, rfl⟩ := hy
  have h' := (mem_chernTuples_pushforward_iff Φ hΦ ha hb hab m κ hx).2 h
  have hz : IsAttachingFamily a (D.w m) := isAttachingFamily_of_isDiagramFamily hk ha m
  have hz' : IsAttachingFamily b (D.w m) := isAttachingFamily_of_isDiagramFamily hk hb m
  have hc := isAttachingFamily_moved (g := Φ) hz
  have hc' := isAttachingFamily_moved (g := Φ) hz'
  rw [hw] at hc hc'
  have hx' := MOV.crosses_comp Φ (fun i => (ha.isSmoothEmbedding i).contMDiff)
    (fun i => (hb.isSmoothEmbedding i).contMDiff) hab
  refine HasLabel.of_equiv hc hc' (isAttachingFamily_of_isDiagramFamily hk' ha' m')
    (isAttachingFamily_of_isDiagramFamily hk' hb' m') hx' hσ hρ (q := Φ ∘ p) (τ := τ)
    (fun i => rfl) ?_
  rw [← hw]
  exact (SymFamily.symmetricMap_mk Φ p) ▸ h'

/-- **Guards** are carried along. -/
theorem AreGuarded.of_carried (hd : E.d = D.d) (hw : Φ (D.w m) = E.w m') {N : ℕ} {f : Flavour}
    {χ : C(D.Surface, AddCircle (1 : ℝ)) →+ ℝ} {c : Fin N → CircleFamily D}
    {c' : Fin N → CircleFamily E} {T T' : Set (Fin N)} (h : AreGuarded χ m f c T T')
    (hc : ∀ i, (range fun k => range (Φ ∘ c i k)) = range (range ∘ c' i)) :
    AreGuarded (χ.comp (ContinuousMap.compAddMonoidHom' (Φ.toHomeomorph : C(D.Surface, E.Surface))))
      m' f c' T T' := by
  obtain ⟨F, hF, hg⟩ := h
  set g : C(D.Surface, E.Surface) := (Φ.toHomeomorph : C(D.Surface, E.Surface))
  have key : ∀ {d : ℕ} (_ : E.d = d) (G : Fin N → CutFamily E.Surface (Fin d)),
      (∀ a, (G a).union = circleSet (c' a)) → IsGuarded G (E.w m')
        (sidePairing (χ.comp (ContinuousMap.compAddMonoidHom' g)) G T) ((-1 : ℤ) ∈ f.levels)
          (T ∪ T') (⋃ a, (G a).union)ᶜ →
        AreGuarded (χ.comp (ContinuousMap.compAddMonoidHom' g)) m' f c' T T' := by
    rintro _ rfl G h h'
    exact ⟨G, h, h'⟩
  have hs : ∀ x, Φ.symm.toHomeomorph (Φ x) = x := fun x => Φ.symm_apply_apply x
  have hu : ∀ a, ((F a).comap Φ.symm.toHomeomorph).union = Φ '' (F a).union := fun a =>
    (CutFamily.union_comap _ _).trans (Φ.toEquiv.image_eq_preimage_symm _).symm
  have hv : ∀ (q : (Fin N → Fin D.d → ℤ) × C(E.Surface, ℝ)) x,
      cutValue (fun a => (F a).comap Φ.symm.toHomeomorph) (Φ x) q =
        cutValue F x (q.1, q.2.comp g) := fun q x => by
    simp only [cutValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, CutFamily.combo_comap, hs]
    rfl
  have hcl : ∀ n : Fin N → Fin D.d → ℤ,
      (cutClass (fun a => (F a).comap Φ.symm.toHomeomorph) n).comp g = cutClass F n := fun n => by
    ext x
    refine (cutClass_apply _ (Φ x)).trans (Eq.trans ?_ (cutClass_apply _ x).symm)
    simp only [CutFamily.combo_comap, hs]
  refine key hd (fun a => (F a).comap Φ.symm.toHomeomorph) (fun a => ?_)
    fun q hq hU k hk hP hle => ?_
  · rw [hu, hF, ← HS.circleSet_diffeomorph_comp Φ (c a)]
    exact circleSet_eq_of_range_eq (hc a)
  obtain ⟨h1, h2⟩ := mem_cutLifts.1 hq
  refine hg (q.1, q.2.comp g) (mem_cutLifts.2 ⟨?_, ?_⟩) hU k (hk.trans ?_) hP fun x hx => ?_
  · rw [← hcl, ← h1]
    rfl
  · rw [← hv, hw, h2]
  · exact congrArg (fun u => -χ u) (hcl _)
  · rw [← hv]
    refine hle _ fun h => hx ?_
    simp only [hu] at h
    obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨a, Φ.injective hyx ▸ hy⟩

/-- **The pairing with a class** is carried along. -/
theorem IsClassPairing.of_carried (hΦ : IsOrientationPreservingOn Φ univ)
    {χ : C(D.Surface, AddCircle (1 : ℝ)) →+ ℝ} {κ : H1 E.Surface}
    (h : IsClassPairing χ (pullback (Φ.toHomeomorph : C(D.Surface, E.Surface)) κ)) :
    IsClassPairing (χ.comp (ContinuousMap.compAddMonoidHom'
      (Φ.toHomeomorph : C(D.Surface, E.Surface)))) κ := by
  obtain ⟨d, a, b, z, ha, hb, hS, hd, h⟩ := h
  refine ⟨d, fun i => Φ ∘ a i, fun i => Φ ∘ b i, Φ z, isAttachingFamily_moved ha,
    isAttachingFamily_moved hb, hS.of_homeomorph Φ.toHomeomorph,
    hd.diffeomorph_comp (fun i => (ha.1 i).contMDiff) (fun i => (hb.1 i).contMDiff) Φ,
    fun u => (h (u.comp (Φ.toHomeomorph : C(D.Surface, E.Surface)))).trans ?_⟩
  have hu : angleClass (u.comp (Φ.toHomeomorph : C(D.Surface, E.Surface))) =
    pullback (Φ.toHomeomorph : C(D.Surface, E.Surface)) (angleClass u) := rfl
  rw [hu]
  refine congrArg (fun n : ℤ => -(n : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [degree_pullback, degree_pullback, degree_pullback, degree_pullback]
  refine congrArg (· * _) ?_
  exact (algebraicIntersection_moved (fun x => hΦ x trivial)
    (ha.1 i).contMDiff (hb.1 i).contMDiff).symm

end FurtherProofs.FloerNaturality
