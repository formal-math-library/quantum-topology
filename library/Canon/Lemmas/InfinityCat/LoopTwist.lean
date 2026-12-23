import Canon.Lemmas.SSet.CocycleLoop
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# A homotopy that is constant at every vertex but is not null-homotopic

The Kan complex `K(ℤ/2, 1) × K(ℤ/2, 2)` of pairs `(b, z)` of cocycles carries the homotopy
`(b, z, t) ↦ (b, z + b ∪ dt)` from the identity to itself.  Its component at every vertex is a
degenerate edge, and no prism on the space compares it with the constant homotopy, as one sees
on the loop given by `b = 1`.

## Main results

* `InfinityCat.LoopTwist.lift_const_twist`: the twist is constant at every vertex.
* `InfinityCat.LoopTwist.whiskerLeft_δ_twistMap`: the twist is homotopic to its own inverse.
* `InfinityCat.LoopTwist.isEmpty_prism`: no map out of the prism exhibits the constant homotopy
  followed by the twist as homotopic to the constant homotopy.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LoopTwist

/-- The coboundary of a `1`-cochain on a `2`-simplex, written out. -/
theorem coboundary_one_apply {X : SSet.{0}} (f : X _⦋1⦌ → ZMod 2) (y : X _⦋2⦌) :
    coboundary f y = f (X.δ 0 y) - f (X.δ 1 y) + f (X.δ 2 y) := by
  simp [coboundary, Fin.sum_univ_three, sub_eq_add_neg]

/-- The coboundary of a `2`-cochain on a `3`-simplex, written out. -/
theorem coboundary_two_apply {X : SSet.{0}} (f : X _⦋2⦌ → ZMod 2) (y : X _⦋3⦌) :
    coboundary f y = f (X.δ 0 y) - f (X.δ 1 y) + f (X.δ 2 y) - f (X.δ 3 y) := by
  simp [coboundary, Fin.sum_univ_four, sub_eq_add_neg]

/-- A `1`-cocycle vanishes on degenerate edges. -/
theorem apply_σ_eq_zero {X : SSet.{0}} {f : X _⦋1⦌ → ZMod 2} (hf : coboundary f = 0)
    (v : X _⦋0⦌) : f (X.σ 0 v) = 0 := by
  have h := congrFun hf (X.σ 0 (X.σ 0 v))
  rw [coboundary_one_apply, Pi.zero_apply] at h
  have h₀ : X.δ 0 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := SSet.δ_comp_σ_self_apply (S := X) 0 _
  have h₁ : X.δ 1 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := SSet.δ_comp_σ_succ_apply (S := X) 0 _
  have h₂ : X.δ 2 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := by
    have e : (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0) ≫ SimplexCategory.σ 0 =
        SimplexCategory.σ (0 : Fin 1) := by decide
    change X.map _ (X.map _ (X.map _ v)) = X.map _ v
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
  rw [h₀, h₁, h₂, sub_self, zero_add] at h
  exact h

/-- The cup product of two `1`-cocycles is a cocycle. -/
theorem coboundary_cup {X : SSet.{0}} {f g : X _⦋1⦌ → ZMod 2} (hf : coboundary f = 0)
    (hg : coboundary g = 0) :
    coboundary (fun s : X _⦋2⦌ => f (X.δ 2 s) * g (X.δ 0 s)) = 0 := by
  funext s
  have e : ∀ {a b : Fin 4} {c d : Fin 3},
      SimplexCategory.δ c ≫ SimplexCategory.δ a = SimplexCategory.δ d ≫ SimplexCategory.δ b →
        X.δ c (X.δ a s) = X.δ d (X.δ b s) := by
    intro a b c d h
    change X.map _ (X.map _ s) = X.map _ (X.map _ s)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  have hf' := congrFun hf (X.δ 3 s)
  have hg' := congrFun hg (X.δ 0 s)
  rw [coboundary_one_apply, Pi.zero_apply] at hf' hg'
  rw [coboundary_two_apply, Pi.zero_apply]
  simp only
  rw [congrArg f (e (a := 0) (c := 2) (b := 3) (d := 0) (by decide)),
    congrArg f (e (a := 1) (c := 2) (b := 3) (d := 1) (by decide)),
    congrArg f (e (a := 2) (c := 2) (b := 3) (d := 2) (by decide)),
    congrArg g (e (a := 1) (c := 0) (b := 0) (d := 0) (by decide)),
    congrArg g (e (a := 2) (c := 0) (b := 0) (d := 1) (by decide)),
    congrArg g (e (a := 3) (c := 0) (b := 0) (d := 2) (by decide))]
  linear_combination g (X.δ 0 (X.δ 0 s)) * hf' - f (X.δ 2 (X.δ 3 s)) * hg'

/-- The Kan complex `K(ℤ/2, 1) × K(ℤ/2, 2)`: pairs of cocycles of degrees `1` and `2`. -/
abbrev space : SSet.{0} := cocycleSpace (ZMod 2) 1 ⊗ cocycleSpace (ZMod 2) 2

/-- The pairs of cocycles form a Kan complex, as a simplicial abelian group. -/
instance kanComplex_space : KanComplex space :=
  letI : ∀ k, AddCommGroup (space.obj k) := fun k => inferInstanceAs
    (AddCommGroup ((cocycleSpace (ZMod 2) 1).obj k × (cocycleSpace (ZMod 2) 2).obj k))
  kanComplex_of_addCommGroup _ fun θ x y =>
    Prod.ext (cocycleSpace.map_add θ x.1 y.1) (cocycleSpace.map_add θ x.2 y.2)

/-- The `1`-cochain of a standard simplex whose value on the edge from `i` to `j` is the class
of `j - i`. -/
def step {n : ℕ} (e : (Δ[n] : SSet.{0}) _⦋1⦌) : ZMod 2 := ((e 1).val : ZMod 2) - ((e 0).val : ZMod 2)

/-- The step is a cocycle. -/
theorem coboundary_step {n : ℕ} : coboundary (step (n := n)) = 0 := by
  funext y
  rw [coboundary_one_apply, Pi.zero_apply]
  change (((y 2).val : ZMod 2) - ((y 1).val : ZMod 2)) -
    (((y 2).val : ZMod 2) - ((y 0).val : ZMod 2)) +
      (((y 1).val : ZMod 2) - ((y 0).val : ZMod 2)) = 0
  ring

/-- The cochain `b ∪ dt` of the product of the space with a standard simplex. -/
def cup {n : ℕ} (s : (space ⊗ Δ[n] : SSet.{0}) _⦋2⦌) : ZMod 2 :=
  cocycleSpace.gen ((cocycleSpace (ZMod 2) 1).δ 2 s.1.1) * step ((Δ[n] : SSet.{0}).δ 0 s.2)

/-- The cochain `b ∪ dt` is a cocycle. -/
theorem coboundary_cup_eq_zero {n : ℕ} : coboundary (cup (n := n)) = 0 :=
  coboundary_cup
    (f := pullCochain (fst space Δ[n] ≫ fst _ _) cocycleSpace.gen)
    (g := pullCochain (snd space Δ[n]) step)
    (by rw [coboundary_pullCochain, cocycleSpace.coboundary_gen]; rfl)
    (by rw [coboundary_pullCochain, coboundary_step]; rfl)

/-- The cochain `z + b ∪ dt` of the product of the space with a standard simplex. -/
def twistCochain (n : ℕ) : (space ⊗ Δ[n] : SSet.{0}) _⦋2⦌ → ZMod 2 :=
  pullCochain (fst space Δ[n] ≫ snd _ _) cocycleSpace.gen + cup

/-- The cochain `z + b ∪ dt` is a cocycle. -/
theorem coboundary_twistCochain (n : ℕ) : coboundary (twistCochain n) = 0 := by
  rw [twistCochain, ← coboundaryHom_apply, map_add, coboundaryHom_apply, coboundaryHom_apply,
    cocycleSpace.coboundary_pullCochain_gen, coboundary_cup_eq_zero, add_zero]

/-- The map `(b, z, t) ↦ (b, z + b ∪ dt)` on the product of the space with `Δ[n]`. -/
def twistMap (n : ℕ) : space ⊗ Δ[n] ⟶ space :=
  CartesianMonoidalCategory.lift (fst space Δ[n] ≫ fst _ _)
    (cocycleSpace.lift (twistCochain n) (coboundary_twistCochain n))

/-- The twist, a homotopy from the identity of the space to itself. -/
def twist : space ⊗ Δ[1] ⟶ space := twistMap 1

/-- Two maps into products of the space with simplices that agree on the space and on `b ∪ dt`
agree after the twisting maps. -/
theorem comp_twistMap_eq {n m : ℕ} {W : SSet.{0}} (j : W ⟶ space ⊗ Δ[n])
    (k : W ⟶ space ⊗ Δ[m]) (hfst : j ≫ fst space Δ[n] = k ≫ fst space Δ[m])
    (h : ∀ s, cup (j.app _ s) = cup (k.app _ s)) : j ≫ twistMap n = k ≫ twistMap m := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (cocycleSpace.hom_ext ?_)
  · simp [twistMap, reassoc_of% hfst]
  · simp only [twistMap, Category.assoc, lift_snd, pullCochain_comp,
      cocycleSpace.pullCochain_lift]
    funext s
    exact congrArg₂ (· + ·) (congrArg (fun x : space _⦋2⦌ => cocycleSpace.gen x.2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋2⦌)) s)) (h s)

/-- A map into the product of the space with a simplex along which `b ∪ dt` vanishes carries the
twisting map to the projection. -/
theorem comp_twistMap {n : ℕ} {W : SSet.{0}} (j : W ⟶ space ⊗ Δ[n])
    (h : ∀ s, cup (j.app _ s) = 0) : j ≫ twistMap n = j ≫ fst space Δ[n] := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (cocycleSpace.hom_ext ?_)
  · simp [twistMap]
  · simp only [twistMap, Category.assoc, lift_snd, pullCochain_comp,
      cocycleSpace.pullCochain_lift]
    funext s
    exact (congrArg (_ + ·) (h s)).trans (add_zero _)

/-- A map into the cylinder on the space along which `b ∪ dt` vanishes carries the twist to the
projection. -/
theorem comp_twist {W : SSet.{0}} (j : W ⟶ space ⊗ Δ[1]) (h : ∀ s, cup (j.app _ s) = 0) :
    j ≫ twist = j ≫ fst space Δ[1] :=
  comp_twistMap j h

/-- The twist starts at the identity. -/
theorem ι₀_twist : ι₀ ≫ twist = 𝟙 space := by
  rw [comp_twist ι₀ fun s => ?_, ι₀_fst]
  exact mul_eq_zero_of_right _ (sub_self ((0 : ℕ) : ZMod 2))

/-- The twist ends at the identity. -/
theorem ι₁_twist : ι₁ ≫ twist = 𝟙 space := by
  rw [comp_twist ι₁ fun s => ?_, ι₁_fst]
  exact mul_eq_zero_of_right _ (sub_self ((1 : ℕ) : ZMod 2))

/-- At every vertex the twist is the constant homotopy. -/
theorem lift_const_twist (x : space _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ twist =
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ fst space Δ[1] := by
  refine comp_twist _ fun s => mul_eq_zero_of_left ?_ _
  have e : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 =
      SimplexCategory.σ (0 : Fin 1) := by decide
  change cocycleSpace.gen ((cocycleSpace (ZMod 2) 1).map (SimplexCategory.δ 2).op
    ((cocycleSpace (ZMod 2) 1).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x.1)) = 0
  rw [← Functor.map_comp_apply, ← op_comp, e]
  exact apply_σ_eq_zero cocycleSpace.coboundary_gen x.1

/-- The twisting map on `space ⊗ Δ[2]` restricts to the twist on the faces opposite to `0` and
`2` and to the projection on the face opposite to `1`: the twist is its own inverse. -/
theorem whiskerLeft_δ_twistMap :
    (space ◁ stdSimplex.δ 2) ≫ twistMap 2 = twist ∧
      (space ◁ stdSimplex.δ 0) ≫ twistMap 2 = twist ∧
      (space ◁ stdSimplex.δ 1) ≫ twistMap 2 = fst space Δ[1] := by
  have h₂ : ∀ a b : Fin 2, (((2 : Fin 3).succAbove b).val : ZMod 2) -
      (((2 : Fin 3).succAbove a).val : ZMod 2) = (b.val : ZMod 2) - (a.val : ZMod 2) := by decide
  have h₀ : ∀ a b : Fin 2, (((0 : Fin 3).succAbove b).val : ZMod 2) -
      (((0 : Fin 3).succAbove a).val : ZMod 2) = (b.val : ZMod 2) - (a.val : ZMod 2) := by decide
  have h₁ : ∀ a b : Fin 2, (((1 : Fin 3).succAbove b).val : ZMod 2) -
      (((1 : Fin 3).succAbove a).val : ZMod 2) = 0 := by decide
  refine ⟨(comp_twistMap_eq (m := 1) _ (𝟙 _)
      ((whiskerLeft_fst _ _).trans (Category.id_comp _).symm) fun s => ?_).trans (Category.id_comp _),
    (comp_twistMap_eq (m := 1) _ (𝟙 _)
      ((whiskerLeft_fst _ _).trans (Category.id_comp _).symm) fun s => ?_).trans (Category.id_comp _),
    (comp_twistMap _ fun s => ?_).trans (whiskerLeft_fst _ _)⟩
  · exact congrArg (_ * ·) (h₂ _ _)
  · exact congrArg (_ * ·) (h₀ _ _)
  · exact mul_eq_zero_of_right _ (h₁ _ _)

/-- The simplex of the prism over the interval with the given vertices. -/
def prismPoint {n : ℕ} (f : Fin (n + 1) →o Fin 2) (g : Fin (n + 1) →o Fin 3) :
    (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋n⦌ :=
  (stdSimplex.objMk f, stdSimplex.objMk g)

/-- No map out of the prism on the space exhibits the constant homotopy as the composite of the
constant homotopy and the twist. -/
theorem isEmpty_prism : ¬ ∃ σ : space ⊗ Δ[2] ⟶ space,
    (space ◁ stdSimplex.δ 2) ≫ σ = fst space Δ[1] ∧
      (space ◁ stdSimplex.δ 0) ≫ σ = twist ∧
      (space ◁ stdSimplex.δ 1) ≫ σ = fst space Δ[1] := by
  rintro ⟨σ, h₂, h₀, h₁⟩
  let b : Δ[1] ⟶ space := CartesianMonoidalCategory.lift (cocycleSpace.lift step coboundary_step)
    (cocycleSpace.lift 0 coboundary_zero)
  let w : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌ → ZMod 2 :=
    pullCochain ((b ▷ Δ[2]) ≫ σ ≫ snd _ _) cocycleSpace.gen
  have hw : coboundary w = 0 := cocycleSpace.coboundary_pullCochain_gen _
  have side₀ : ∀ p, w ((Δ[1] ◁ stdSimplex.δ 0).app _ p) =
      step ((Δ[1] : SSet.{0}).δ 2 p.1) * step ((Δ[1] : SSet.{0}).δ 0 p.2) := by
    intro p
    have e : (Δ[1] ◁ stdSimplex.δ 0) ≫ (b ▷ Δ[2]) ≫ σ ≫ snd _ _ =
        (b ▷ Δ[1]) ≫ cocycleSpace.lift (twistCochain 1) (coboundary_twistCochain 1) := by
      rw [whisker_exchange_assoc, reassoc_of% h₀, twist, twistMap, lift_snd]
    refine (congrFun (congrArg (fun φ => pullCochain φ cocycleSpace.gen) e) p).trans ?_
    rw [pullCochain_comp, cocycleSpace.pullCochain_lift]
    change cocycleSpace.gen ((cocycleSpace.lift 0 coboundary_zero).app _ p.1) +
      cocycleSpace.gen ((cocycleSpace (ZMod 2) 1).δ 2
        ((cocycleSpace.lift step coboundary_step).app _ p.1)) * _ = _
    rw [← δ_naturality_apply]
    have z := congrFun (cocycleSpace.pullCochain_lift (A := ZMod 2) (n := 2)
      (X := (Δ[1] : SSet.{0})) 0 coboundary_zero) p.1
    have o := congrFun (cocycleSpace.pullCochain_lift step coboundary_step)
      ((Δ[1] : SSet.{0}).δ 2 p.1)
    rw [pullCochain_apply] at z o
    rw [z, o, Pi.zero_apply, zero_add]
    rfl
  have side : ∀ (i : Fin 3), (space ◁ stdSimplex.δ i) ≫ σ = fst space Δ[1] →
      ∀ p, w ((Δ[1] ◁ stdSimplex.δ i).app _ p) = 0 := by
    intro i hi p
    have e : (Δ[1] ◁ stdSimplex.δ i) ≫ (b ▷ Δ[2]) ≫ σ ≫ snd _ _ =
        fst Δ[1] Δ[1] ≫ cocycleSpace.lift 0 coboundary_zero := by
      rw [whisker_exchange_assoc, reassoc_of% hi, whiskerRight_fst_assoc, lift_snd]
    refine (congrFun (congrArg (fun φ => pullCochain φ cocycleSpace.gen) e) p).trans ?_
    rw [pullCochain_comp, cocycleSpace.pullCochain_lift]
    rfl
  have ends : w (prismPoint (OrderHom.const _ 0) OrderHom.id) =
      w (prismPoint (OrderHom.const _ 1) OrderHom.id) := by
    refine congrArg (fun x => cocycleSpace.gen ((σ ≫ snd _ _).app _ x)) (Prod.ext ?_ rfl)
    refine Prod.ext ?_ ?_
    · refine Subtype.ext (funext fun s => ?_)
      change step _ = step _
      have key : ∀ (c : Fin 2) (θ : ⦋1⦌ ⟶ ⦋2⦌), step ((Δ[1] : SSet.{0}).map θ.op
          (stdSimplex.objMk (OrderHom.const _ c))) = 0 := fun c θ => sub_self _
      exact (key 0 (stdSimplex.objEquiv s)).trans (key 1 (stdSimplex.objEquiv s)).symm
    · rfl
  have face : ∀ (n : ℕ) (i : Fin (n + 2)) (f : Fin (n + 2) →o Fin 2) (g : Fin (n + 2) →o Fin 3)
      (f' : Fin (n + 1) →o Fin 2) (g' : Fin (n + 1) →o Fin 3),
      (∀ j, f (i.succAbove j) = f' j) → (∀ j, g (i.succAbove j) = g' j) →
      (Δ[1] ⊗ Δ[2] : SSet.{0}).δ i (prismPoint f g) = prismPoint f' g' :=
    fun n i f g f' g' hf hg => Prod.ext (DFunLike.ext _ _ hf) (DFunLike.ext _ _ hg)
  let A : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋3⦌ :=
    prismPoint ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
  let B : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋3⦌ :=
    prismPoint ⟨![0, 0, 1, 1], by decide⟩ ⟨![0, 1, 1, 2], by decide⟩
  let C : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋3⦌ :=
    prismPoint ⟨![0, 1, 1, 1], by decide⟩ ⟨![0, 0, 1, 2], by decide⟩
  have sq : ∀ (i : Fin 3) (f : Fin 3 →o Fin 2) (g : Fin 3 →o Fin 2) (g' : Fin 3 →o Fin 3),
      (∀ j, g' j = i.succAbove (g j)) → prismPoint f g' =
        (Δ[1] ◁ stdSimplex.δ i).app (op ⦋2⦌) (stdSimplex.objMk f, stdSimplex.objMk g) :=
    fun i f g g' h => Prod.ext rfl (DFunLike.ext _ _ h)
  have hA := congrFun hw A
  have hB := congrFun hw B
  have hC := congrFun hw C
  rw [coboundary_two_apply, Pi.zero_apply] at hA hB hC
  rw [face 2 0 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![1, 2, 2], by decide⟩ (by decide) (by decide),
    face 2 1 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 2, 2], by decide⟩ (by decide) (by decide),
    face 2 2 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 3 _ _ (OrderHom.const _ 0) OrderHom.id (by decide) (by decide),
    (congrArg w (sq 0 _ ⟨![0, 1, 1], by decide⟩ _ (by decide))).trans (side₀ _),
    (congrArg w (sq 1 _ ⟨![0, 1, 1], by decide⟩ _ (by decide))).trans (side 1 h₁ _)] at hA
  rw [face 2 0 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![1, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 1 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 2 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 3 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 1], by decide⟩ (by decide) (by decide),
    (congrArg w (sq 0 _ ⟨![0, 0, 1], by decide⟩ _ (by decide))).trans (side₀ _),
    (congrArg w (sq 2 _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 1], by decide⟩ (by decide))).trans (side 2 h₂ _)] at hB
  rw [face 2 0 _ _ (OrderHom.const _ 1) OrderHom.id (by decide) (by decide),
    face 2 1 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 2 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 0, 2], by decide⟩ (by decide) (by decide),
    face 2 3 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩ (by decide) (by decide),
    (congrArg w (sq 1 _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 0, 2], by decide⟩ (by decide))).trans (side 1 h₁ _),
    (congrArg w (sq 2 _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩ (by decide))).trans (side 2 h₂ _)] at hC
  have a₀ : step ((Δ[1] : SSet.{0}).δ 2
      (stdSimplex.objMk ⟨![0, 0, 1], by decide⟩ : (Δ[1] : SSet.{0}) _⦋2⦌)) = 0 := sub_self _
  have b₁ : step ((Δ[1] : SSet.{0}).δ 2
      (stdSimplex.objMk ⟨![0, 1, 1], by decide⟩ : (Δ[1] : SSet.{0}) _⦋2⦌)) = 1 := sub_zero _
  have b₀ : step ((Δ[1] : SSet.{0}).δ 0
      (stdSimplex.objMk ⟨![0, 0, 1], by decide⟩ : (Δ[1] : SSet.{0}) _⦋2⦌)) = 1 := sub_zero _
  rw [a₀] at hA
  rw [b₁, b₀] at hB
  refine (one_ne_zero : (1 : ZMod 2) ≠ 0) ?_
  linear_combination hB - hA - hC - ends

end LoopTwist

end InfinityCat
