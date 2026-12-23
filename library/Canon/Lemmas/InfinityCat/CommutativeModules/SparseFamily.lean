import Canon.Lemmas.InfinityCat.CommutativeModules.FamiliesOver
import Canon.Lemmas.InfinityCat.CommutativeModules.SupportExtension

/-!
# Families on the sparse semi-inert maps

A sparse semi-inert map out of `{*, 1, …, n}` is null or factors through exactly one of the
projections to `{*, 1}`.  So `n` families of modules over one algebra at `{*, 1}` glue, with the
algebra on null maps, to one family on the sparse maps (compare Lurie, *Higher algebra*, proof of
Proposition 3.3.3.18).

## Main results

* `InfinityCat.SemiInertFrom.exists_precomp_rho_eq`
* `InfinityCat.SemiInertFrom.exists_sparseFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension InfinityCat.JoinChains

namespace InfinityCat.SemiInertFrom

variable {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m}

/-- Precomposition with an inert map is faithful. -/
instance (hf : FinPtd.IsInert f) : (precomp hf).Faithful where
  map_injective h := hom_ext (congrArg (fun g ↦ g.hom.right) h)

/-- Precomposition with an inert map is full. -/
instance (hf : FinPtd.IsInert f) : (precomp hf).Full where
  map_surjective g := ⟨homMk g.hom.right
    (hf.cancel ((Category.assoc _ _ _).symm.trans (arr_comp g))), hom_ext rfl⟩

/-- Precomposition with an inert map is injective. -/
theorem precomp_obj_injective (hf : FinPtd.IsInert f) :
    Function.Injective (precomp hf).obj := by
  rintro ⟨⟨l, T, β⟩, hβ⟩ ⟨⟨l', T', β'⟩, hβ'⟩ h
  obtain rfl : l = l' := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : T = T' := congrArg (fun a : SemiInertFrom.{u} n ↦ a.obj.right) h
  have e : HEq (f ≫ β : FinPtd.of.{u} n ⟶ T) (f ≫ β') :=
    congr_arg_heq (fun a : SemiInertFrom.{u} n ↦ arr a) h
  obtain rfl : β = β' := hf.cancel (eq_of_heq e)
  rfl

/-- The projections to the points are inert. -/
theorem isInert_rho_point (i : Fin n) : FinPtd.IsInert (FinPtd.rho.{u} n i) :=
  NFin.isInertEdge_rho.{u} n i

/-- The projections to the points, precomposed. -/
abbrev precompRho (i : Fin n) : SemiInertFrom.{u} 1 ⥤ SemiInertFrom.{u} n :=
  precomp (isInert_rho_point.{u} i)

/-- Precomposed with a projection, only that point can survive. -/
theorem eq_none_precompRho (i : Fin n) (a : SemiInertFrom.{u} 1) {j : Fin n} (hj : j ≠ i) :
    arr ((precompRho i).obj a) j = none :=
  congrArg (fun o ↦ Option.bind o (arr a)) (if_neg hj)

/-- Precomposed with a projection, a map is null only if it was. -/
theorem isNull_of_isNull_precompRho (i : Fin n) (a : SemiInertFrom.{u} 1)
    (h : FinPtd.IsNull (arr ((precompRho i).obj a))) : FinPtd.IsNull (arr a) := fun x ↦ by
  obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg (fun o ↦ Option.bind o (arr a))
    (if_pos rfl : FinPtd.rho.{u} n i i = some (0 : Fin 1))).symm.trans (h i)

/-- Sparse maps precomposed with a projection. -/
theorem isSparse_precompRho (i : Fin n) (a : SemiInertFrom.{u} 1) :
    IsSparse ((precompRho i).obj a) := fun _ _ hj hj' ↦
  (not_not.1 (mt (eq_none_precompRho i a) hj)).trans
    (not_not.1 (mt (eq_none_precompRho i a) hj')).symm

/-- A map killing all points but one factors through the projection to that one. -/
theorem exists_precompRho_obj_eq (i : Fin n) (a : SemiInertFrom.{u} n)
    (h : ∀ j, j ≠ i → arr a j = none) : ∃ a₁, (precompRho i).obj a₁ = a := by
  obtain ⟨⟨l, T, α⟩, hα⟩ := a
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  let β : FinPtd.of.{u} 1 ⟶ T := fun _ ↦ α i
  refine ⟨mk β fun x y _ _ ↦ Subsingleton.elim (α := Fin 1) _ _,
    ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk (0 : Fin 1) T) (funext fun j ↦ ?_))⟩
  change Option.bind (if j = i then some (0 : Fin 1) else none) β = α j
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl]
    rfl
  · rw [if_neg hj]
    exact (h j hj).symm

/-- A chain of sparse maps that is not null factors through one projection. -/
theorem exists_precomp_rho_eq {d : SimplexCategoryᵒᵖ} (z : (chainsIn (Sparse n) : SSet.{u}).obj d)
    (hz : z.1 ∉ (null n).obj d) :
    ∃ (i : Fin n) (z₁ : (nerve (SemiInertFrom.{u} 1)).obj d),
      (nerveMap (precompRho i)).app d z₁ = z.1 := by
  obtain ⟨z, hs⟩ := z
  let z' : ComposableArrows (SemiInertFrom.{u} n) d.unop.len := z
  have hdown : ∀ (l : Fin (d.unop.len + 1)) j, arr (z'.obj 0) j = none →
      arr (z'.obj l) j = none :=
    fun l j hj ↦ eq_none_of_hom (z'.map (homOfLE (Fin.zero_le l))) hj
  have hne : ¬ ∀ j, arr (z'.obj 0) j = none := fun h ↦
    hz fun l j ↦ hdown l j (h j)
  obtain ⟨i, hi⟩ := not_forall.1 hne
  obtain ⟨z₁, hz₁⟩ := exists_comp_eq (precompRho i) z' fun l ↦
    exists_precompRho_obj_eq i _ fun j hj ↦ hdown l j <| by
      by_contra hne'
      exact hj (hs 0 j i hne' hi)
  exact ⟨i, z₁, hz₁⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- On inert arrows the algebra is coCartesian. -/
theorem isCoCartesianEdge_algebraSection {e : NFin.{u} _⦋1⦌} (he : NFin.IsInertEdge e) :
    IsCoCartesianEdge q ((algebraSection q A).app _ e) :=
  ((isOperadMap_algebraSection q A).2 e ⟨he, isCoCartesianEdge_id e⟩).2

/-- **Families at the points glue on the sparse maps.** -/
theorem exists_sparseFamily {K : SSet.{u}} (H : Fin n → (nerve (SemiInertFrom.{u} 1) ⊗ K ⟶ C))
    (hH : ∀ i, H i ≫ q = fst _ _ ≫ targets 1)
    (hnull : ∀ i d z k, z ∈ (null 1).obj d →
      (H i).app d (z, k) = (algebraSection q A).app d ((targets 1).app d z))
    (hinert : ∀ i t, SemiInertOver.IsInertPreserving _ q (lift (𝟙 _) (SSet.const t) ≫ H i)) :
    ∃ B : (chainsIn (Sparse n) : SSet.{u}) ⊗ K ⟶ C,
      B ≫ q = fst _ _ ≫ (chainsIn (Sparse n)).ι ≫ targets n ∧
        (∀ d z k, z.1 ∈ (null n).obj d →
          B.app d (z, k) = (algebraSection q A).app d ((targets n).app d z.1)) ∧
        (∀ i d z₁ k (hz : (nerveMap (precompRho i)).app d z₁ ∈ (chainsIn (Sparse n)).obj d),
          B.app d (⟨_, hz⟩, k) = (H i).app d (z₁, k)) ∧
        ∀ t, IsSparseInert q (lift (𝟙 _) (SSet.const t) ≫ B) := by
  let N : SSet.{u} := nerve (SemiInertFrom.{u} n) ⊗ K
  let S : N.Subcomplex := (null n).preimage (fst _ _)
  let φ : ∀ _ : Fin n, nerve (SemiInertFrom.{u} 1) ⊗ K ⟶ N := fun i ↦ nerveMap (precompRho i) ▷ K
  let v : N ⟶ NFin.{u} := fst _ _ ≫ targets n
  have halg : ∀ d y, q.app d ((algebraSection q A).app d y) = y := fun d y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (isOperadMap_algebraSection q A).1 d) y
  obtain ⟨T, hTA, hTφ, hTv⟩ := exists_glue_family S φ (S.ι ≫ v ≫ algebraSection q A) H q v
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ halg d (v.app d x.1))
    (fun i ↦ by rw [hH]; rfl)
    (fun i d x hx ↦ by
      obtain ⟨z₁, k⟩ := x
      exact hnull i d z₁ k fun l ↦ isNull_of_isNull_precompRho i _ (hx l))
    (fun i i' d x x' hx hxx' ↦ by
      obtain ⟨z₁, k⟩ := x
      obtain ⟨z₁', k'⟩ := x'
      obtain rfl : k = k' := congrArg Prod.snd hxx'
      have e : (z₁ : ComposableArrows (SemiInertFrom.{u} 1) d.unop.len) ⋙ precompRho i =
          (z₁' : ComposableArrows (SemiInertFrom.{u} 1) d.unop.len) ⋙ precompRho i' :=
        congrArg Prod.fst hxx'
      obtain rfl : i = i' := by
        by_contra hne
        refine hx fun l j ↦ ?_
        by_cases hj : j = i
        · have el := CategoryTheory.Functor.congr_obj e l
          refine (congrArg (fun a : SemiInertFrom.{u} n ↦ arr a j = none) el).mpr ?_
          exact eq_none_precompRho i' _ fun hj' ↦ hne (hj.symm.trans hj')
        · exact eq_none_precompRho i _ hj
      obtain rfl : z₁ = z₁' := comp_cancel (precomp_obj_injective _) e
      rfl)
  have hle : (chainsIn (Sparse n)).preimage (fst (nerve (SemiInertFrom.{u} n)) K) ≤
      S ⊔ ⨆ i, Subcomplex.range (φ i) := by
    rintro d ⟨z, k⟩ hz
    by_cases hn : z ∈ (null n).obj d
    · exact Or.inl hn
    obtain ⟨i, z₁, hz₁⟩ := exists_precomp_rho_eq ⟨z, hz⟩ hn
    exact le_sup_right (α := N.Subcomplex) d
      (le_iSup (fun i ↦ Subcomplex.range (φ i)) i d ⟨(z₁, k), Prod.ext hz₁ rfl⟩)
  let B : (chainsIn (Sparse n) : SSet.{u}) ⊗ K ⟶ C :=
    Subcomplex.lift ((chainsIn (Sparse n)).ι ▷ K) (by
      rintro d _ ⟨x, rfl⟩
      exact hle d x.1.2) ≫ T
  have hBA : ∀ d z k, z.1 ∈ (null n).obj d →
      B.app d (z, k) = (algebraSection q A).app d ((targets n).app d z.1) := fun d z k hz ↦
    congrArg (fun ψ : (S : SSet.{u}) ⟶ C ↦ ψ.app d ⟨(z.1, k), hz⟩) hTA
  have hBφ : ∀ i d z₁ k (hz : (nerveMap (precompRho i)).app d z₁ ∈ (chainsIn (Sparse n)).obj d),
      B.app d (⟨_, hz⟩, k) = (H i).app d (z₁, k) := fun i d z₁ k hz ↦
    congrArg (fun ψ : nerve (SemiInertFrom.{u} 1) ⊗ K ⟶ C ↦ ψ.app d (z₁, k)) (hTφ i)
  refine ⟨B, ?_, hBA, hBφ, fun t a a' h ha hh ↦ ?_⟩
  · change (_ ≫ T) ≫ q = _
    rw [Category.assoc, hTv]
    rfl
  let w := sparseEdge h ha
  let kt : K _⦋1⦌ := (SSet.const t : (chainsIn (Sparse n) : SSet.{u}) ⟶ K).app _ w
  change IsCoCartesianEdge q (B.app _ (w, kt))
  by_cases hn : w.1 ∈ (null n).obj (op ⦋1⦌)
  · rw [hBA _ w kt hn]
    exact isCoCartesianEdge_algebraSection A hh
  obtain ⟨i, z₁, hz₁⟩ := exists_precomp_rho_eq w hn
  have hz : (nerveMap (precompRho i)).app _ z₁ ∈ (chainsIn (Sparse n)).obj (op ⦋1⦌) :=
    hz₁.symm ▸ w.2
  have e : w = ⟨_, hz⟩ := Subtype.ext hz₁.symm
  rw [e, hBφ i _ z₁ kt hz]
  have h' : NFin.IsInertEdge ((targets 1).app _ z₁) := by
    have e' : (targets n).app _ ((nerveMap (precompRho i)).app _ z₁) = (targets 1).app _ z₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (precomp_target
        (isInert_rho_point.{u} i)) _) z₁
    rw [← e', hz₁]
    exact hh
  obtain ⟨a₁, b₁, g, hg⟩ := ComposableArrows.mk₁_surjective z₁
  rw [hg] at h' ⊢
  have hkey := (hinert i t).2 a₁ b₁ g (Subsingleton.elim (α := Fin 1) _ _) h'
  exact hkey

end InfinityCat.SemiInertFrom
