import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetProduct
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitUnion

/-!
# A vertex without selected strings

On an edge without selected points the bundle has one junction at each label, the new label
being the old one, and at a vertex whose sides and corners have no selected point the net keeps
the state: its entries are `1` at the junctions of the old labels and `0` otherwise.

## Main results

* `LatticeConjectures.Modular.junctionMap_emptyBundle`: from no strings to an empty bundle.
* `LatticeConjectures.Modular.existsUnique_emptyJunction`: the junctions of an empty bundle.
* `LatticeConjectures.Modular.kernelEntry_netKernels_idle`: the entries at an idle vertex.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {w : Bool → List α}

/-- The junctions of the product of two empty words keep the label. -/
theorem eq_of_junction_unitPair (j : LatticeConjectures.Junction T (𝟙_ T.Obj ⊗ 𝟙_ T.Obj)) :
    j.1 = j.2.1 ∧ ∀ j' : LatticeConjectures.Junction T (𝟙_ T.Obj ⊗ 𝟙_ T.Obj),
      j'.2.1 = j.2.1 → j' = j := by
  have key : ∀ j : LatticeConjectures.Junction T (𝟙_ T.Obj ⊗ 𝟙_ T.Obj), j = ⟨j.2.1, j.2.1,
      ⟨(T.one, j.2.1), (⟨(T.one, T.one), (gen T T.one, gen T T.one), T.unitR T.one⟩,
        gen T j.2.1), T.unitR j.2.1⟩⟩ := by
    rintro ⟨a', a, ⟨p, q⟩, ⟨⟨⟨p₁, p₂⟩, ⟨⟨⟨⟩, h₁⟩, ⟨⟨⟩, h₂⟩⟩, i⟩, ⟨⟨⟩, h⟩⟩, i'⟩
    revert h₁ h₂ h
    rintro (rfl : p₁ = T.one) (rfl : p₂ = T.one) (rfl : q = a)
    obtain rfl := T.vacuum_left T.one p i
    obtain rfl := T.unitR_unique T.one i
    obtain rfl := T.vacuum_left q a' i'
    obtain rfl := T.unitR_unique q i'
    rfl
  refine ⟨congrArg Sigma.fst (key j), fun j' h => ?_⟩
  rw [key j', key j, h]

/-- An empty bundle has one junction at each old label, with the same new label. -/
theorem existsUnique_emptyJunction (h : w = fun _ => []) (a : M) :
    (∀ j : LatticeConjectures.Junction T (wordBundle T pt w), j.1 = j.2.1) ∧
      ∃! j : LatticeConjectures.Junction T (wordBundle T pt w), j.2.1 = a := by
  subst h
  let j₀ : LatticeConjectures.Junction T (𝟙_ T.Obj ⊗ 𝟙_ T.Obj) := ⟨a, a,
    ⟨(T.one, a), (⟨(T.one, T.one), (gen T T.one, gen T T.one), T.unitR T.one⟩, gen T a),
      T.unitR a⟩⟩
  exact ⟨fun j => (eq_of_junction_unitPair (T := T) j).1, j₀, rfl,
    fun j hj => (eq_of_junction_unitPair (T := T) j₀).2 j hj⟩

/-- No strings go to two empty words with weight one. -/
theorem junctionMap_leftUnitor_inv (a : M)
    (j : LatticeConjectures.Junction T (𝟙_ T.Obj ⊗ 𝟙_ T.Obj)) :
    junctionMap (λ_ (𝟙_ T.Obj)).inv (vacuumJunction a) j = if j.2.1 = a then 1 else 0 := by
  by_cases hl : j.2.1 = a
  · rw [if_pos hl, ← (eq_of_junction_unitPair j).2
      ⟨a, a, ⟨(T.one, a), (⟨(T.one, T.one), (gen T T.one, gen T T.one), T.unitR T.one⟩, gen T a),
        T.unitR a⟩⟩ hl.symm]
    refine (junctionMap_mk _ _ _).trans ((tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_)
    rw [if_pos rfl]
    refine Eq.trans (congrArg₂ (· * ·) ?_ (Matrix.one_apply_eq _)) (one_mul _)
    exact (Matrix.one_apply_eq (gen T T.one) : (1 : Matrix ((simpleObj T T.one).carrier T.one)
      ((simpleObj T T.one).carrier T.one) ℂ) _ _ = 1)
  · rw [if_neg hl]
    by_contra h0
    exact hl (labels_of_junctionMap_ne_zero h0).2

/-- No strings go to an empty bundle with weight one. -/
theorem junctionMap_emptyBundle (h : w = fun _ => []) (x : LatticeConjectures.Junction T (𝟙_ T.Obj))
    (j : LatticeConjectures.Junction T (wordBundle T pt w)) :
    junctionMap (emptyBundle pt h) x j = if j.2.1 = x.1 then 1 else 0 := by
  subst h
  rw [show emptyBundle pt (rfl : (fun _ : Bool => ([] : List α)) = _) =
    (λ_ (𝟙_ T.Obj)).inv from Category.comp_id _, eq_vacuumJunction x]
  exact junctionMap_leftUnitor_inv x.1 j

variable {D : Type u} {V E F P : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P} {act : P → Bool} {lab : P → M}
  {B : T.Braiding}

/-- **The entries of a net at an idle vertex.** Without selected points on the sides and the
corners of a vertex its state is kept. -/
theorem kernelEntry_netKernels_idle
    {b : {dir : E → D // Γ.IsBranching dir}} {r : D}
    (hR : bundleWord L act b.1 (Γ.edge r) = fun _ => [])
    (h₁ : bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 r)) = fun _ => [])
    (h₂ : bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 r)) = fun _ => [])
    (hc : ∀ out i, cornerWord L act r out i = []) (y y' : Σ a b c, T.V a b c)
    (jr : LatticeConjectures.Junction T (netBundle L act b.1 T lab (Γ.edge r)))
    (j₁ : LatticeConjectures.Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.firstLeg b.1 r))))
    (j₂ : LatticeConjectures.Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.secondLeg b.1 r)))) :
    kernelEntry (netKernels L act lab B b r) y (y', jr, j₁, j₂) =
      if y' = y ∧ jr.2.1 = y.2.2.1 ∧ j₁.2.1 = y.1 ∧ j₂.2.1 = y.2.1 then 1 else 0 := by
  classical
  have split : ∀ out, kernelEntry (netFamily L act b.1 lab B r out).kernel y (y', jr, j₁, j₂) =
      if y' = y ∧ jr.2.1 = y.2.2.1 ∧ j₁.2.1 = y.1 ∧ j₂.2.1 = y.2.1 then 1 else 0 := by
    intro out
    let g : ∀ {e : E}, bundleWord L act b.1 e = (fun _ => []) →
        (𝟙_ T.Obj ⟶ netBundle L act b.1 T lab e) := fun h => emptyBundle (pointLabel L lab) h
    have happ : (netFamily L act b.1 lab B r out).kernel =
        (unitFamily.restrict (adjointHom (g hR)) (g h₁) (g h₂)).kernel := by
      funext a b' c ψ u
      have hw : ∀ A A', g hR ▷ (A ⊗ A') ≫ (netFamily L act b.1 lab B r out).app A A' =
          unitFamily.app A A' ≫ ((g h₁ ▷ A) ⊗ₘ (g h₂ ▷ A')) := by
        intro A A'
        exact wordFamily_empty (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out)
          B
          (W := ⟨_, _, _, cornerWord L act r out⟩) hR h₁ h₂ (funext (hc out)) A A'
      have hq := (emptyBundle_unitary (T := T) (pointLabel L lab) hR).2
      simp only [SplitFamily.kernel, SplitFamily.restrict, ← hw, ← comp_whiskerRight_assoc]
      rw [show adjointHom (g hR) ≫ g hR = 𝟙 _ from hq, id_whiskerRight, Category.id_comp]
    rw [happ, SplitFamily.kernelEntry_restrict]
    have hg : ∀ {e : E} (h : bundleWord L act b.1 e = fun _ => [])
        (x : LatticeConjectures.Junction T (𝟙_ T.Obj))
        (j : LatticeConjectures.Junction T (netBundle L act b.1 T lab e)),
        junctionMap (g h) x j = if j.2.1 = x.1 then 1 else 0 := fun h =>
      junctionMap_emptyBundle h
    simp only [junctionMap_adjointHom, hg, kernelEntry_unitFamily, apply_ite (star (R := ℂ)),
      star_one, star_zero]
    rw [Finset.sum_eq_single (vacuumJunction y.2.2.1), Finset.sum_eq_single (vacuumJunction y.1),
      Finset.sum_eq_single (vacuumJunction y.2.1)]
    · simp only [Prod.mk.injEq]
      by_cases hy : y' = y <;> by_cases hr : jr.2.1 = y.2.2.1 <;> by_cases ha : j₁.2.1 = y.1 <;>
        simp [hy, hr, ha, vacuumJunction]
      all_goals congr 1
    all_goals first
      | exact fun h => absurd (Finset.mem_univ _) h
      | intro x _ hx
        simp only [Prod.mk.injEq, hx, and_false, if_false, mul_zero, Finset.sum_const_zero,
          false_and]
  rw [netKernels_eq_ite]
  by_cases ho : b.1 (Γ.edge r) = r
  · rw [if_pos ho]
    refine (SplitFamily.kernelEntry_mirror _ _ _).trans ?_
    rw [split, apply_ite (star (R := ℂ)), star_one, star_zero]
  · rw [if_neg ho]
    exact split _

end LatticeConjectures.Modular
