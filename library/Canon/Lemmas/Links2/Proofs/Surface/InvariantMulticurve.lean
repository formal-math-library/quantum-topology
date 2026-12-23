import Canon.Lemmas.Links2.Proofs.Surface.ConjugacyMulticurve
import Canon.Published2.ReductionSystem
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# Multicurves that automorphisms keep

The algorithm for the conjugacy problem works with automorphisms of the group of a closed surface,
and with the elements that the curves of a multicurve carry. By the theorem of Dehn, Nielsen and
Baer the automorphisms are those of homeomorphisms, up to inner ones. They keep the elements up to
conjugation and inverse exactly when the curves are a reduction system of these homeomorphisms.

## Main results

* `Published2.Links.InvariantMulticurve.isotopicB_iff`
* `Published2.Links.InvariantMulticurve.isReductionSystem_iff`
* `Published2.Links.InvariantMulticurve.isInvariantMulticurve_iff`
-/

open Set Function Topology Surface FundamentalGroup
open scoped Manifold ContDiff
open Homeomorph.MappingClassGroup (toOuterMulAut)
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace Published2.Links.InvariantMulticurve

section Isotopy

variable {S : Type} [TopologicalSpace S] {G : ℕ} {x : S} {γ δ : C(Circle, S)}
  {u v : FundamentalGroup S x}

/-- The closed curve on the real line that runs along a map of the circle. -/
noncomputable def turn (γ : C(Circle, S)) (t : ℝ) : S :=
  γ (Circle.exp (2 * Real.pi * t))

/-- The closed curve is continuous. -/
theorem continuous_turn (γ : C(Circle, S)) : Continuous (turn γ) := by
  unfold turn
  fun_prop

/-- The closed curve has period one. -/
theorem periodic_turn (γ : C(Circle, S)) : Periodic (turn γ) 1 := fun t => by
  simp only [turn, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]

/-- The closed curve along an embedding is injective up to its period. -/
theorem injective_turn (hγ : IsEmbedding γ) (s t : ℝ) (h : turn γ s = turn γ t) :
    ∃ n : ℤ, t = s + n :=
  (ConjugacyMulticurve.injective_iff_of_turn fun _ => rfl).1 hγ.injective s t h

/-- The closed curve runs through the image of the circle. -/
theorem range_turn (γ : C(Circle, S)) : range (turn γ) = range γ :=
  (ConjugacyMulticurve.range_eq_of_turn fun _ => rfl).symm

/-- A class is represented by a map of the circle when it is by the closed curve along it. -/
theorem loopRepresents_turn : Canon.LoopRepresents (turn γ) u ↔ RepresentsLoop u γ :=
  Topology.loopRepresents_iff_representsLoop fun _ => rfl

/-- The map of the circle run backwards. -/
noncomputable def reverse (γ : C(Circle, S)) : C(Circle, S) :=
  γ.comp ⟨fun z => z⁻¹, continuous_inv⟩

/-- The reversed map of the circle gives the reversed closed curve. -/
theorem turn_reverse (γ : C(Circle, S)) (t : ℝ) : turn (reverse γ) t = turn γ (-1 * t) := by
  simp [turn, reverse, ← Circle.exp_neg]

/-- The reverse of an embedding is an embedding. -/
theorem isEmbedding_reverse (hγ : IsEmbedding γ) : IsEmbedding (reverse γ) :=
  hγ.comp (Homeomorph.inv Circle).isEmbedding

/-- The reversed map has the same image. -/
theorem range_reverse (γ : C(Circle, S)) : range (reverse γ) = range γ :=
  (Homeomorph.inv Circle).surjective.range_comp γ

/-- The reversed map represents the inverse class. -/
theorem representsLoop_reverse (h : RepresentsLoop u γ) : RepresentsLoop u⁻¹ (reverse γ) :=
  h.inv fun _ => rfl

/-- Simple closed curves of a closed surface with conjugate classes are isotopic. -/
theorem isotopicB_of_isConj (hS : IsOfType S G 0 0) (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (hu : RepresentsLoop u γ) (hv : RepresentsLoop v δ) (h1 : u ≠ 1) (h : IsConj u v) :
    IsotopicB (range γ) (range δ) := by
  have hP : IsPuncturedSurface (id : S → S) G 0 := ⟨hS, IsOpenEmbedding.id, by simp, by simp⟩
  obtain ⟨H, hp, h0, h1'⟩ := (loopRepresents_turn.2 hu).exists_homotopy
    (loopRepresents_turn.2 (hv.iff_isConj.2 h.symm)) (periodic_turn γ) (periodic_turn δ)
  rw [← range_turn γ, ← range_turn δ]
  refine hP.isotopicB_of_loopHomotopic (continuous_turn γ) (periodic_turn γ) (injective_turn hγ)
    (continuous_turn δ) (periodic_turn δ) (injective_turn hδ) (fun z hz => h1 ?_)
    ⟨H, H.continuous, h0 0 le_rfl, h1' 1 le_rfl, hp⟩
  obtain ⟨ℓ, p, hℓ, hu'⟩ := loopRepresents_of_loopHomotopic hz (loopRepresents_turn.2 hu)
  obtain rfl : ℓ = Path.refl _ := Path.ext (funext fun t => hℓ t)
  exact hu'.trans (ConjugacyMulticurve.fromPath_trans_refl_trans_symm p)

/-- **Isotopic curves.** Two simple closed curves of a closed surface, one of them with a class that
is not trivial, are isotopic exactly when the class of one is conjugate to that of the other or to
its inverse. -/
theorem isotopicB_iff (hS : IsOfType S G 0 0) (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (hu : RepresentsLoop u γ) (hv : RepresentsLoop v δ) (h1 : u ≠ 1) :
    IsotopicB (range γ) (range δ) ↔ IsConj u v ∨ IsConj u v⁻¹ := by
  have : T2Space S := hS.t2Space
  constructor
  · intro h
    rw [← range_turn γ, ← range_turn δ] at h
    obtain ⟨ε, hε, hh⟩ := exists_sign_loopHomotopic_of_isotopicB (continuous_turn γ)
      (periodic_turn γ) (injective_turn hγ) (continuous_turn δ) (periodic_turn δ)
      (injective_turn hδ) h
    have := loopRepresents_of_loopHomotopic hh (loopRepresents_turn.2 hu)
    rcases hε with rfl | rfl
    · simp only [one_mul] at this
      exact .inl ((loopRepresents_turn.1 this).isConj hv)
    · rw [← funext (turn_reverse δ)] at this
      exact .inr ((loopRepresents_turn.1 this).isConj (representsLoop_reverse hv))
  · rintro (h | h)
    · exact isotopicB_of_isConj hS hγ hδ hu hv h1 h
    · rw [← range_reverse δ]
      exact isotopicB_of_isConj hS hγ (isEmbedding_reverse hδ) hu (representsLoop_reverse hv) h1 h

end Isotopy

/-- The class of the image of a closed curve under a homeomorphism. -/
theorem representsLoop_mulAut {S : Type} [TopologicalSpace S] {x : S} {γ : C(Circle, S)}
    {a : Concat S x} (h : RepresentsLoop a.unop γ) (f : S ≃ₜ S) (p : Path (f x) x) :
    RepresentsLoop (f.mulAutFundamentalGroup p a).unop ((f : C(S, S)).comp γ) :=
  (representsLoop_mulEquivOfPath_iff p).2 (h.map (f : C(S, S)))

/-- Under an isomorphism with the fundamental group, conjugate elements are conjugate. -/
theorem isConj_unop_iff {H : Type*} [Group H] {S : Type} [TopologicalSpace S] {x : S}
    (e : H ≃* Concat S x) {a b : H} : IsConj (e a).unop (e b).unop ↔ IsConj a b := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(e.symm (.op c))⁻¹, e.injective (MulOpposite.unop_injective ?_)⟩
    simp [← hc, mul_assoc]
  · rintro ⟨c, rfl⟩
    exact ⟨(e c).unop⁻¹, by simp [mul_assoc]⟩

variable {G k : ℕ}

/-- **Reduction systems.** Let the curves `γ` of an essential multicurve of a closed surface carry
the elements `C` of its group, and let a homeomorphism induce the outer class of an automorphism
`φ`. Then the curves are a reduction system of the homeomorphism exactly when `φ` carries every
element of `C` to a conjugate of one of them or of its inverse. -/
theorem isReductionSystem_iff {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    (hS : IsOfType S G 0 0) {x : S} (e : SurfaceGroup G ≃* Concat S x) {γ : Fin k → C(Circle, S)}
    (hγ : ∀ j, IsEmbedding (γ j)) {C : Fin k → SurfaceGroup G}
    (hC : ∀ j, RepresentsLoop (e (C j)).unop (γ j)) (h1 : ∀ j, C j ≠ 1)
    (hM : IsEssentialMulticurve (range fun j => range (γ j))) {f : S ≃ₜ S}
    {φ : MulAut (SurfaceGroup G)}
    (hφ : toOuterMulAut x (.mk f) = QuotientGroup.mk (MulAut.congr e φ)) :
    IsReductionSystem f (range fun j => range (γ j)) ↔
      ∀ j, ∃ j' z, φ (C j) = z * C j' * z⁻¹ ∨ φ (C j) = z * (C j')⁻¹ * z⁻¹ := by
  let p : Path (f x) x := PathConnectedSpace.somePath _ _
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 ((Homeomorph.toOuterMulAut_eq_mk x f p).symm.trans hφ)
  have hr : ∀ j, RepresentsLoop (e (φ (C j))).unop ((f : C(S, S)).comp (γ j)) := fun j => by
    have h : f.mulAutFundamentalGroup p (MulAut.conj c (e (C j))) = e (φ (C j)) := by
      rw [← MulAut.mul_apply]
      exact (DFunLike.congr_fun ((congrArg _ hc).trans (mul_inv_cancel_left _ _)) _).trans (by simp)
    rw [← h, (representsLoop_mulAut (hC j) f p).iff_isConj, isConj_unop_iff, isConj_iff]
    exact ⟨c, rfl⟩
  have key : ∀ j j', IsotopicB (f '' range (γ j)) (range (γ j')) ↔
      ∃ z, φ (C j) = z * C j' * z⁻¹ ∨ φ (C j) = z * (C j')⁻¹ * z⁻¹ := fun j j' => by
    rw [← range_comp]
    refine (isotopicB_iff hS (f.isEmbedding.comp (hγ j)) (hγ j') (hr j) (hC j') ?_).trans ?_
    · exact fun h => h1 j ((map_eq_one_iff φ φ.injective).1
        ((map_eq_one_iff e e.injective).1 ((MulOpposite.unop_eq_one_iff _).1 h)))
    · rw [← MulOpposite.unop_inv, ← map_inv, isConj_unop_iff, isConj_unop_iff, isConj_comm,
        isConj_iff, isConj_comm, isConj_iff, ← exists_or]
      simp only [eq_comm]
  constructor
  · intro h j
    obtain ⟨_, ⟨j', rfl⟩, h'⟩ := h.exists_isotopicB _ ⟨j, rfl⟩
    exact ⟨j', (key j j').1 h'⟩
  · refine fun h => ⟨hM, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨j', h'⟩ := h j
    exact ⟨_, ⟨j', rfl⟩, (key j j').2 h'⟩

/-- The disjoint simple closed curves of a multicurve of a closed surface, no two of them isotopic,
are an essential multicurve, when there is one at all. -/
theorem isEssentialMulticurve_iff [NeZero k] {S : Type} [TopologicalSpace S]
    (hS : IsOfType S G 0 0) {γ : Fin k → C(Circle, S)} (hγ : ∀ j, IsEmbedding (γ j)) :
    (Injective fun j => range (γ j)) ∧ IsEssentialMulticurve (range fun j => range (γ j)) ↔
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
        Surface.IsMulticurve (⋃ j, range (γ j)) ∧
        Pairwise fun i j => ¬ IsotopicB (range (γ i)) (range (γ j)) := by
  have : T2Space S := hS.t2Space
  have : CompactSpace S := hS.compactSpace
  have hc : ∀ j, IsSimpleClosedCurve (range (γ j)) := fun j => ⟨γ j, hγ j, rfl⟩
  constructor
  · rintro ⟨hi, -, -, he, hp⟩
    have hp' : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) ∧
        ¬ IsotopicB (range (γ i)) (range (γ j)) := fun i j hij => hp ⟨i, rfl⟩ ⟨j, rfl⟩ (hi.ne hij)
    exact ⟨fun i j hij => (hp' hij).1, ⟨k, _, fun j => ⟨hc j, (he _ ⟨j, rfl⟩).2.1⟩,
      fun i j hij => (hp' hij).1, rfl⟩, fun i j hij => (hp' hij).2⟩
  · rintro ⟨hd, hM, hi⟩
    refine ⟨fun i j h => by_contra fun hij => ?_, range_nonempty _, finite_range _, ?_, ?_⟩
    · have hd' : Disjoint (range (γ i)) (range (γ j)) := hd hij
      rw [show range (γ i) = range (γ j) from h] at hd'
      exact (hc j).isConnected.nonempty.ne_empty (disjoint_self.1 hd')
    · rintro _ ⟨j, rfl⟩
      exact ⟨hc j, ConjugacyMulticurve.not_boundsDisk_of_isMulticurve hc hd hM j,
        not_isPeripheralLoop_of_compactSpace _⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hij : i ≠ j := fun h => hij (h ▸ rfl)
      exact ⟨hd hij, hi hij⟩

/-- **Multicurves that automorphisms keep.** Elements of the group of a closed surface, at least
one, form a multicurve that automorphisms keep in the sense of the conjugacy problem exactly when,
for some identification of the group with the fundamental group of a closed surface of that genus,
they are carried by the curves of an essential multicurve which is a reduction system for every
homeomorphism that induces the outer class of one of the automorphisms. -/
theorem isInvariantMulticurve_iff [NeZero k] {r : ℕ} (φ : Fin r → MulAut (SurfaceGroup G))
    (C : Fin k → SurfaceGroup G) :
    NormalSurfaces.Conjugacy.IsInvariantMulticurve φ C ↔
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : PathConnectedSpace S) (x : S)
        (e : SurfaceGroup G ≃* Concat S x) (γ : Fin k → C(Circle, S)),
        IsOfType S G 0 0 ∧ (∀ j, IsEmbedding (γ j)) ∧ (Injective fun j => range (γ j)) ∧
        (∀ j, RepresentsLoop (e (C j)).unop (γ j)) ∧
        IsEssentialMulticurve (range fun j => range (γ j)) ∧
        ∀ i (f : S ≃ₜ S), toOuterMulAut x (.mk f) = QuotientGroup.mk (MulAut.congr e (φ i)) →
          IsReductionSystem f (range fun j => range (γ j)) := by
  have h1 : NormalSurfaces.Conjugacy.IsMulticurve C → ∀ j, C j ≠ 1 := by
    rintro ⟨_, _, _, _, _, _, _, _, -, -, h, -⟩
    exact h
  constructor
  · rintro ⟨hC, hφ⟩
    obtain ⟨S, _, x, e, γ, hS, hγ, hd, hM, hi, hr⟩ := (ConjugacyMulticurve.isMulticurve_iff C).1 hC
    obtain ⟨hinj, hess⟩ := (isEssentialMulticurve_iff hS hγ).2 ⟨hd, hM, hi⟩
    have : PathConnectedSpace S := by
      obtain ⟨Φ⟩ := hS.nonempty_homeomorph_standard
      have : PathConnectedSpace (standard G) :=
        isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier G)
      exact Φ.symm.surjective.pathConnectedSpace Φ.symm.continuous
    exact ⟨S, inferInstance, inferInstance, x, e, γ, hS, hγ, hinj, hr, hess, fun i f hf =>
      (isReductionSystem_iff hS e hγ hr (h1 hC) hess hf).2 (hφ i)⟩
  · rintro ⟨S, _, _, x, e, γ, hS, hγ, hinj, hr, hess, hf⟩
    obtain ⟨hd, hM, hi⟩ := (isEssentialMulticurve_iff hS hγ).1 ⟨hinj, hess⟩
    have hC := (ConjugacyMulticurve.isMulticurve_iff C).2 ⟨S, _, x, e, γ, hS, hγ, hd, hM, hi, hr⟩
    refine ⟨hC, fun i => ?_⟩
    have hG : 1 ≤ G := Nat.one_le_iff_ne_zero.2 fun h => h1 hC 0 <| by
      subst h
      exact DFunLike.congr_fun (PresentedGroup.ext (φ := .id _) (ψ := 1) fun s => s.1.elim0) (C 0)
    obtain ⟨m, hm⟩ := (toOuterMulAut_surjective_proved hG hS x).2.2
      (QuotientGroup.mk (MulAut.congr e (φ i)))
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective m
    exact (isReductionSystem_iff hS e hγ hr (h1 hC) hess hm).1 (hf i f hm)

end Published2.Links.InvariantMulticurve
