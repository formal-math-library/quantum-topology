/-
Disjoint handles on an oriented surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Handles
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.Surface.ComplFinset
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.TorusType

/-!
# Disjoint handles on an oriented surface

An oriented surface of genus `g` with one puncture contains `g` disjoint handles, each given near
two circles which cross in one point.

## Main definitions

* `HandleCalculus.Gompf.IsHandleSystem`: disjoint handles.

## Main results

* `HandleCalculus.Gompf.exists_isHandleSystem`: a surface of genus `g` with one puncture contains
  `g` disjoint handles.
-/

open Set Function Filter Topology TopologicalSpace BordismB BordismB.ClosedOrientedManifold
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

/-- Disjoint handles on an oriented surface: each is given by a positive map of the torus near two
circles which cross in one point. -/
structure IsHandleSystem [IsManifold I ∞ S] (o : Manifold.Orientation I S) {ι : Type*}
    (ε : ι → Circle × Circle → S) : Prop where
  isLocalDiffeomorphAt : ∀ i, ∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) I ∞ (ε i) p
  preservesAt : ∀ i, ∀ p ∈ wedge,
    (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt o (ε i) p
  injOn : ∀ i, InjOn (ε i) wedge
  disjoint : Pairwise fun i j => Disjoint (ε i '' wedge) (ε j '' wedge)

variable [IsManifold I ∞ S] [IsManifold I' ∞ S'] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' S'} {ι : Type*} {ε : ι → Circle × Circle → S}

/-- Handles are carried by a map which is a positive local diffeomorphism on them. -/
theorem IsHandleSystem.comp (h : IsHandleSystem o ε) {k : S → S'} {A : Set S}
    (hA : ∀ i, ∀ p ∈ wedge, ε i p ∈ A)
    (hk : ∀ x ∈ A, IsLocalDiffeomorphAt I I' ∞ k x ∧ o.PreservesAt o' k x)
    (hi : InjOn k A) : IsHandleSystem o' fun i => k ∘ ε i where
  isLocalDiffeomorphAt i p hp :=
    (h.isLocalDiffeomorphAt i p hp).comp _ _ (hk _ (hA i p hp)).1
  preservesAt i p hp := (hk _ (hA i p hp)).2.comp (h.preservesAt i p hp)
    ((hk _ (hA i p hp)).1.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt i p hp).mdifferentiableAt (by simp))
  injOn i := hi.comp (h.injOn i) (hA i)
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact disjoint_left.1 (h.disjoint hij) ⟨p, hp, rfl⟩
      ⟨q, hq, hi (hA j q hq) (hA i p hp) he⟩

/-- One more handle. -/
theorem IsHandleSystem.cons {n : ℕ} {ε : Fin n → Circle × Circle → S} (h : IsHandleSystem o ε)
    {ε₀ : Unit → Circle × Circle → S} (h₀ : IsHandleSystem o ε₀)
    (hd : ∀ i, ∀ p ∈ wedge, ∀ q ∈ wedge, ε i p ≠ ε₀ () q) :
    IsHandleSystem o (Fin.cons (ε₀ ()) ε : Fin (n + 1) → Circle × Circle → S) where
  isLocalDiffeomorphAt := Fin.cases (h₀.isLocalDiffeomorphAt ()) h.isLocalDiffeomorphAt
  preservesAt := Fin.cases (h₀.preservesAt ()) h.preservesAt
  injOn := Fin.cases (h₀.injOn ()) h.injOn
  disjoint := by
    have key : ∀ i : Fin n, Disjoint (ε i '' wedge) (ε₀ () '' wedge) := fun i => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
      exact hd i p hp q hq he.symm
    refine Fin.cases (Fin.cases (fun hij => absurd rfl hij) fun j _ => (key j).symm) fun i => ?_
    exact Fin.cases (fun _ => key i) fun j hij => h.disjoint fun e => hij (congrArg Fin.succ e)

/-- A positive embedding of an open part of a manifold is given by a map of the manifold. -/
theorem exists_extend_opens {U : Opens S} [Nonempty U] (Φ : U ≃ₘ^∞⟮I, I'⟯ S')
    (hΦ : (o.restrictOpens U).Preserves o' Φ) :
    ∃ k : S → S', InjOn k U ∧ ∀ x ∈ U, IsLocalDiffeomorphAt I I' ∞ k x ∧ o.PreservesAt o' k x := by
  have hl : LeftInverse (invFun (Subtype.val : U → S)) Subtype.val :=
    leftInverse_invFun Subtype.val_injective
  have hk : (Φ ∘ invFun (Subtype.val : U → S)) ∘ Subtype.val = Φ :=
    funext fun x => congrArg Φ (hl x)
  refine ⟨Φ ∘ invFun Subtype.val, fun x hx y hy he => ?_, fun x hx => ?_⟩
  · have := Φ.injective he
    rw [hl ⟨x, hx⟩, hl ⟨y, hy⟩] at this
    exact congrArg Subtype.val this
  · have hv := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) U ⟨x, hx⟩
    have hd := Manifold.isLocalDiffeomorphAt_of_comp_right hv
      (hk.symm ▸ Φ.isLocalDiffeomorph ⟨x, hx⟩)
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (o.restrictOpens_preserves U ⟨x, hx⟩)
      (hk.symm ▸ hΦ ⟨x, hx⟩) (hd.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))⟩

/-- The torus with two punctures contains a handle. -/
theorem exists_isHandleSystem_one [FiniteDimensional ℝ E] (o : Manifold.Orientation I S)
    (hS : Surface.IsOfType S 1 0 2) :
    ∃ ε : Unit → Circle × Circle → S, IsHandleSystem o ε := by
  have h1 : Circle.exp 1 ≠ 1 := fun h => by
    have := Circle.arg_exp (x := 1) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    rw [h] at this
    simp at this
  have h2 : Circle.exp 2 ≠ 1 := fun h => by
    have := Circle.arg_exp (x := 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    rw [h] at this
    simp at this
  have h12 : Circle.exp 1 ≠ Circle.exp 2 := fun h => by
    have h3 := Circle.arg_exp (x := 1) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    rw [h, Circle.arg_exp (x := 2) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])] at h3
    norm_num at h3
  classical
  let V : Finset (Circle × Circle) := {(Circle.exp 1, Circle.exp 1), (Circle.exp 1, Circle.exp 2)}
  let U : Opens (Circle × Circle) := ⟨(V : Set (Circle × Circle))ᶜ,
    V.finite_toSet.isClosed.isOpen_compl⟩
  have hU : ∀ p ∈ wedge, p ∈ U := by
    rintro ⟨a, b⟩ hab hV
    have hV' : (a, b) = (Circle.exp 1, Circle.exp 1) ∨ (a, b) = (Circle.exp 1, Circle.exp 2) := by
      simpa [V] using hV
    rcases hV' with hV' | hV' <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hV' <;>
      rcases hab with hab | hab
    exacts [h1 hab, h1 hab, h1 hab, h2 hab]
  have hV : V.card = 2 := Finset.card_pair fun h => h12 (Prod.mk.inj h).2
  have hT : Surface.IsOfType U 1 0 2 := by
    have := Surface.isOfType_torus.compl_finset_opens V
    rwa [hV] at this
  have : Nonempty U := ⟨⟨(1, 1), hU _ (Or.inl rfl)⟩⟩
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    ((Surface.circleOrientation.prod Surface.circleOrientation).restrictOpens U) o hT hS
  obtain ⟨k, hki, hk⟩ := exists_extend_opens Φ hΦ
  exact ⟨fun _ => k, fun _ p hp => (hk p (hU p hp)).1, fun _ p hp => (hk p (hU p hp)).2,
    fun _ => hki.mono hU, fun i j hij => absurd rfl hij⟩

/-- The disc followed by `g` handles contains `g` disjoint handles. -/
theorem exists_isHandleSystem_bordism (g : ℕ) :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 1) circle,
      Hom.mk W = ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow g) ∧
        Surface.IsOfType W.carrier g 1 0 ∧
          ∃ ε : Fin g → Circle × Circle → W.carrier, IsHandleSystem W.orientation ε := by
  induction g with
  | zero =>
    obtain ⟨W, hW, ht⟩ := StableMappingClass.exists_isOfType_one_circle 0
    exact ⟨W, hW, ht, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ g ih =>
    obtain ⟨W, hW, -, ε, hε⟩ := ih
    obtain ⟨E, hE⟩ := Hom.exists_rep handle
    obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing W E
    have hX : Hom.mk X =
        ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow (g + 1)) := by
      rw [handlePow_succ, ← Category.assoc, ← hW, ← hE]
      exact (Hom.comp_eq_of_isComp ⟨W, E, X, j₁, j₂, rfl, rfl, rfl, h⟩).symm
    obtain ⟨-, -, hXt⟩ := StableMappingClass.connected_genus_type X (g := g + 1)
      (hX ▸ compCount_mk_disc_comp_handlePow (g + 1))
      (hX ▸ genusSum_mk_disc_comp_handlePow (g + 1))
    obtain ⟨-, -, hEt⟩ := StableMappingClass.connected_genus_type E (g := 1)
      (hE ▸ compCount_handle) (hE ▸ genusSum_handle)
    rw [StableMappingClass.card_circles_empty, card_circles_circle, Nat.zero_add] at hXt
    rw [card_circles_circle] at hEt
    let U : Opens E.carrier := ⟨(𝓡∂ 2).interior E.carrier,
      (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
    obtain ⟨ε₀, hε₀⟩ := exists_isHandleSystem_one (E.orientation.restrictOpens U)
      (hEt.interior (𝓡∂ 2) finrank_euclideanSpace_fin)
    have hEi : ∀ x ∈ (𝓡∂ 2).interior E.carrier, x ∉ E.inCollar '' {p | p.1.1 0 = 0} :=
      fun x hx hxs => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨hx, E.boundary_eq ▸ Or.inl hxs⟩
    have hWi : ∀ x ∈ (𝓡∂ 2).interior W.carrier, x ∉ W.outCollar '' {p | p.1.1 0 = 0} :=
      fun x hx hxs => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨hx, W.boundary_eq ▸ Or.inr hxs⟩
    have hεi : ∀ i, ∀ p ∈ wedge, ε i p ∈ (𝓡∂ 2).interior W.carrier := fun i p hp =>
      ((hε.isLocalDiffeomorphAt i p hp).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    have h₁ := hε.comp (k := j₁) hεi
      (fun x hx => ⟨h.isLocalDiffeomorphAt_left x (hWi x hx), h.preservesAt_left x (hWi x hx)⟩)
      h.injective_left.injOn
    have h₂ := hε₀.comp (k := j₂ ∘ Subtype.val) (A := univ) (fun _ _ _ => mem_univ _)
      (fun x _ => ⟨(Manifold.isLocalDiffeomorph_subtype_val U x).comp _ _
          (h.isLocalDiffeomorphAt_right x (hEi x x.2)),
        (h.preservesAt_right x (hEi x x.2)).comp (E.orientation.restrictOpens_preserves U x)
          ((h.isLocalDiffeomorphAt_right x (hEi x x.2)).mdifferentiableAt (by simp))
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U x).mdifferentiableAt (by simp))⟩)
      (h.injective_right.comp Subtype.val_injective).injOn
    refine ⟨X, hX, hXt, _, h₁.cons h₂ fun i p hp q hq he => ?_⟩
    obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 he
    exact hWi _ (hεi i p hp) ((IsGluing.mem_outSeam_iff W _).2 ⟨y, hy⟩)

/-- **A surface of genus `g` with one puncture contains `g` disjoint handles.** -/
theorem exists_isHandleSystem [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) {g : ℕ}
    (hS : Surface.IsOfType S g 0 1) :
    ∃ ε : Fin g → Circle × Circle → S, IsHandleSystem o ε := by
  obtain ⟨W, -, hW, ε, hε⟩ := exists_isHandleSystem_bordism g
  let U : Opens W.carrier := ⟨(𝓡∂ 2).interior W.carrier,
    (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have hU : Surface.IsOfType U g 0 1 := hW.interior (𝓡∂ 2) finrank_euclideanSpace_fin
  have := hU.infinite.nonempty
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (W.orientation.restrictOpens U) o hU hS
  obtain ⟨k, hki, hk⟩ := exists_extend_opens Φ hΦ
  exact ⟨_, hε.comp (fun i p hp => ((hε.isLocalDiffeomorphAt i p hp).isInteriorPoint_iff
    (by simp)).1 BoundarylessManifold.isInteriorPoint) hk hki⟩

end HandleCalculus.Gompf
