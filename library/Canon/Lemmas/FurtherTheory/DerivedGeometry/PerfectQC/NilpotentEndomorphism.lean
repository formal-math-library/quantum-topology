import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Locally nilpotent endomorphisms of compact objects

Let functors that preserve countable coproducts jointly detect isomorphisms.  An endomorphism of
a compact object that each of them makes nilpotent is nilpotent: the telescope of the endomorphism
is then contractible, and the inclusion of the first summand lifts to finitely many summands.

## Main results

* `CategoryTheory.Triangulated.CompactThick.exists_pow_eq_zero_of_locally_nilpotent`.
-/

open CategoryTheory Limits Preadditive

universe w v u v' u'

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The telescope of an endomorphism becomes invertible under a functor that preserves the
coproduct and makes the endomorphism nilpotent. -/
theorem isIso_map_telescope {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X : C} (t : End X) [HasCoproduct fun _ : ULift.{w} ℕ => X]
    [PreservesColimit (Discrete.functor fun _ : ULift.{w} ℕ => X) F] {N : ℕ}
    (hN : (F.mapEnd X t) ^ N = 0) :
    IsIso (F.map (Sigma.desc fun n : ULift.{w} ℕ => Sigma.ι (fun _ : ULift.{w} ℕ => X) n -
      t ≫ Sigma.ι (fun _ : ULift.{w} ℕ => X) ⟨n.down + 1⟩)) := by
  let Y := fun _ : ULift.{w} ℕ => X
  let φ : ∐ Y ⟶ ∐ Y := Sigma.desc fun n => Sigma.ι Y n - t ≫ Sigma.ι Y ⟨n.down + 1⟩
  let T : End (F.obj X) := F.mapEnd X t
  have L := isColimitOfHasCoproductOfPreservesColimit F Y
  let g : ℕ → ℕ → (F.obj X ⟶ F.obj (∐ Y)) := fun n m => (T ^ m : End _) ≫ F.map (Sigma.ι Y ⟨n + m⟩)
  let ψ : F.obj (∐ Y) ⟶ F.obj (∐ Y) :=
    Cofan.IsColimit.desc L fun n => ∑ m ∈ Finset.range N, g n.down m
  have hψ : ∀ n, F.map (Sigma.ι Y n) ≫ ψ = ∑ m ∈ Finset.range N, g n.down m := fun n =>
    Cofan.IsColimit.fac L _ n
  have hφ : ∀ n, F.map (Sigma.ι Y n) ≫ F.map φ =
      F.map (Sigma.ι Y n) - T ≫ F.map (Sigma.ι Y ⟨n.down + 1⟩) := fun n => by
    rw [← F.map_comp, Sigma.ι_desc, F.map_sub, F.map_comp]
    rfl
  have hsum : ∀ n, ∑ m ∈ Finset.range N, (g n m - g n (m + 1)) = F.map (Sigma.ι Y ⟨n⟩) :=
      fun n => by
    rw [Finset.sum_range_sub']
    simp only [g, T, hN, Limits.zero_comp, sub_zero, pow_zero, End.one_def, Category.id_comp,
      Nat.add_zero]
  refine ⟨ψ, Cofan.IsColimit.hom_ext L _ _ fun n => ?_, Cofan.IsColimit.hom_ext L _ _ fun n => ?_⟩
  · change F.map (Sigma.ι Y n) ≫ F.map φ ≫ ψ = F.map (Sigma.ι Y n) ≫ 𝟙 _
    rw [← Category.assoc, hφ, sub_comp, Category.assoc, hψ, hψ, comp_sum, Category.comp_id]
    refine Eq.trans ?_ (hsum n.down)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g, pow_succ, End.mul_def, Category.assoc]
    rw [show n.down + 1 + m = n.down + (m + 1) by omega]
  · change F.map (Sigma.ι Y n) ≫ ψ ≫ F.map φ = F.map (Sigma.ι Y n) ≫ 𝟙 _
    rw [← Category.assoc, hψ, sum_comp, Category.comp_id]
    refine Eq.trans ?_ (hsum n.down)
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g, pow_succ', End.mul_def, Category.assoc, comp_sub, hφ]
    rfl

/-- **A locally nilpotent endomorphism of a compact object is nilpotent.** -/
theorem exists_pow_eq_zero_of_locally_nilpotent {X : C} (hX : factorsFiniteSums.{w} C X)
    [HasCoproduct fun _ : ULift.{w} ℕ => X] {ι : Type*} {D : ι → Type u'}
    [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)] (F : ∀ i, C ⥤ D i) [∀ i, (F i).Additive]
    [∀ i, PreservesColimit (Discrete.functor fun _ : ULift.{w} ℕ => X) (F i)]
    (hdet : ∀ {A B : C} (f : A ⟶ B), (∀ i, IsIso ((F i).map f)) → IsIso f) (t : End X)
    (ht : ∀ i, ∃ N : ℕ, ((F i).mapEnd X t) ^ N = 0) : ∃ N : ℕ, t ^ N = 0 := by
  classical
  let Y := fun _ : ULift.{w} ℕ => X
  let φ : ∐ Y ⟶ ∐ Y := Sigma.desc fun n => Sigma.ι Y n - t ≫ Sigma.ι Y ⟨n.down + 1⟩
  have : IsIso φ := hdet φ fun i => (ht i).elim fun N hN => isIso_map_telescope (F i) t hN
  let x : X ⟶ ∐ Y := Sigma.ι Y ⟨0⟩ ≫ inv φ
  have hx : x ≫ φ = Sigma.ι Y ⟨0⟩ := by simp [x]
  obtain ⟨s, hs⟩ := hX Y x
  let a : ℕ → End X := fun j => x ≫ sigmaProj Y ⟨j⟩
  have h0 : φ ≫ sigmaProj Y ⟨0⟩ = sigmaProj Y ⟨0⟩ := Sigma.hom_ext _ _ fun n => by
    rw [← Category.assoc, Sigma.ι_desc, sub_comp, Category.assoc,
      ι_sigmaProj_of_ne Y (i := ⟨n.down + 1⟩) (fun h => Nat.succ_ne_zero _ (congrArg ULift.down h)),
      comp_zero, sub_zero]
  have hsucc : ∀ j, φ ≫ sigmaProj Y ⟨j + 1⟩ = sigmaProj Y ⟨j + 1⟩ - sigmaProj Y ⟨j⟩ ≫ t :=
    fun j => Sigma.hom_ext _ _ fun n => by
      rw [← Category.assoc, Sigma.ι_desc, sub_comp, comp_sub, Category.assoc,
        ← Category.assoc _ _ t]
      congr 1
      by_cases h : n = ⟨j⟩
      · subst h
        rw [ι_sigmaProj_self, ι_sigmaProj_self, Category.comp_id, Category.id_comp]
      · rw [ι_sigmaProj_of_ne Y h, ι_sigmaProj_of_ne Y (i := ⟨n.down + 1⟩) (fun e => h
          (ULift.ext _ _ (Nat.succ_injective (congrArg ULift.down e)))), comp_zero, zero_comp]
  have ha : ∀ j, a j = t ^ j := by
    intro j
    induction j with
    | zero =>
      change x ≫ sigmaProj Y ⟨0⟩ = _
      rw [← h0, ← Category.assoc, hx, ι_sigmaProj_self]
      rfl
    | succ j ih =>
      have e : x ≫ (sigmaProj Y ⟨j + 1⟩ - sigmaProj Y ⟨j⟩ ≫ t) = 0 := by
        rw [← hsucc, ← Category.assoc, hx,
          ι_sigmaProj_of_ne Y (fun h => Nat.succ_ne_zero j (congrArg ULift.down h).symm)]
      rw [comp_sub, sub_eq_zero, ← Category.assoc] at e
      rw [pow_succ', ← ih]
      exact e
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (s.image ULift.down)
  refine ⟨j, (ha j).symm.trans ?_⟩
  have hj' : (⟨j⟩ : ULift.{w} ℕ) ∉ s := fun h => hj (Finset.mem_image_of_mem _ h)
  change x ≫ sigmaProj Y ⟨j⟩ = 0
  rw [← hs, Category.assoc, sigmaRestrict, sum_comp, Finset.sum_eq_zero, comp_zero]
  intro i hi
  rw [Category.assoc, ι_sigmaProj_of_ne Y (fun h : i = ⟨j⟩ => hj' (h ▸ hi)), comp_zero]

end CategoryTheory.Triangulated.CompactThick
