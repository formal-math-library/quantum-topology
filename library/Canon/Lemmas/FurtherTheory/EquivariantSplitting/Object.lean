import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Equivalence
import Canon.MatrixFactorization.Equivariant.Category

/-!
# Equivariant factorizations without corrections

In the homotopy category every equivariant factorization is isomorphic to its strict form, whose
differential commutes with the unipotent radicals and has no corrections.

## Main definitions

* `FurtherTheory.EquivariantSplitting.strictObject`: the strict form of a factorization.

## Main results

* `FurtherTheory.EquivariantSplitting.isIso_fromStrict`: a factorization is isomorphic to its strict
  form.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool}

section Plain

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- The elements for which maps are equivariant: all of `G × T^ℓ × T_sc`, or only `T^ℓ`. -/
def weightGroup (G : Type) [Group G] (n ℓ : ℕ) : Bool → Subgroup (StrongGroup G n ℓ)
  | true => ⊤
  | false => ((MonoidHom.fst G _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd G _))).ker

theorem mem_weightGroup_false {s : StrongGroup G n ℓ} :
    s ∈ weightGroup G n ℓ false ↔ s.1 = 1 ∧ s.2.2 = 1 :=
  MonoidHom.mem_ker.trans Prod.ext_iff

theorem isHomogeneousIf_iff {f : S.Field W W'} : S.IsHomogeneousIf graded ρ σ ρ' σ' p f ↔
    IsHomogeneousFor S (weightGroup G n ℓ graded) ρ σ ρ' σ' p f := by
  cases graded with
  | true =>
    exact ⟨fun h => ⟨h.regular, h.parity, fun s _ => h.equivariant s⟩,
      fun h => ⟨h.regular, h.parity, fun s => h.equivariant s trivial⟩⟩
  | false =>
    refine ⟨fun h => ⟨h.1, h.2.1, fun s hs T z w => ?_⟩,
      fun h => ⟨h.regular, h.parity, fun c T z w => ?_⟩⟩
    · obtain ⟨g, c, s⟩ := s
      obtain ⟨rfl, rfl⟩ := mem_weightGroup_false.1 hs
      simpa using h.2.2 c T z w
    · simpa using h.equivariant (1, c, 1) (mem_weightGroup_false.2 ⟨rfl, rfl⟩) T z w

/-- The projection to the factors that act: the identity, or the projection to `B^ℓ`. -/
def actingPart (G : Type) [Group G] (n ℓ : ℕ) : Bool → EquivGroup G n ℓ →* EquivGroup G n ℓ
  | true => MonoidHom.id _
  | false => (MonoidHom.inr G _).comp ((MonoidHom.inl _ _).comp ((MonoidHom.fst _ _).comp
      (MonoidHom.snd G _)))

theorem actingPart_rootSubgroup (a : Root n ℓ) (t : ℂ) :
    actingPart G n ℓ graded (rootSubgroup a t) = rootSubgroup a t := by
  cases graded <;> rfl

theorem actingPart_strongIncl {s : StrongGroup G n ℓ} (hs : s ∈ weightGroup G n ℓ graded) :
    actingPart G n ℓ graded (strongIncl G n ℓ s) = strongIncl G n ℓ s := by
  cases graded with
  | true => rfl
  | false =>
    obtain ⟨g, c, s⟩ := s
    obtain ⟨rfl, rfl⟩ := mem_weightGroup_false.1 hs
    rfl

theorem isRationalRep_comp_actingPart (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (ρ.comp (actingPart G n ℓ graded)) := fun w => by
  cases graded with
  | true => exact hρ w
  | false =>
    refine comp_mem_regularMaps (fun h => actingPart G n ℓ false h) (fun a ha => ?_) (hρ w)
    refine comp_mem_of_generators (ψ := fun h => actingPart G n ℓ false h) (fun a _ => ?_)
      entry_mem_equivGroupRing inv_entry_mem_equivGroupRing (fun f _ => ?_) ha
    · exact (equivGroupRing R₀ n ℓ).algebraMap_mem (a 1)
    · exact (equivGroupRing R₀ n ℓ).algebraMap_mem (f 1)

theorem ce_comp_actingPart (m : Finset (Root n ℓ) → S.Point → W) :
    S.ce (ρ.comp (actingPart G n ℓ graded)) m = S.ce ρ m := by
  have h : ∀ a, S.lieForm (ρ.comp (actingPart G n ℓ graded)) a m = S.lieForm ρ a m := fun a =>
    funext fun T => congrArg curveDeriv (funext fun t => funext fun z => by
      rw [mapRep_apply, mapRep_apply, MonoidHom.comp_apply, actingPart_rootSubgroup])
  simp only [ce, ceOn, h]

/-- Homogeneity depends only on the elements that maps are equivariant for. -/
theorem isHomogeneousIf_of_eq {ρ₁ : Representation ℂ (EquivGroup G n ℓ) W}
    {ρ₁' : Representation ℂ (EquivGroup G n ℓ) W'} {f : S.Field W W'}
    (hf : IsHomogeneousFor S (weightGroup G n ℓ graded) ρ₁ σ ρ₁' σ' p f)
    (h : ∀ s ∈ weightGroup G n ℓ graded, ρ (strongIncl G n ℓ s) = ρ₁ (strongIncl G n ℓ s))
    (h' : ∀ s ∈ weightGroup G n ℓ graded, ρ' (strongIncl G n ℓ s) = ρ₁' (strongIncl G n ℓ s)) :
    S.IsHomogeneousIf graded ρ σ ρ' σ' p f :=
  isHomogeneousIf_iff.2 ⟨hf.regular, hf.parity, fun s hs T z w => by
    rw [h s hs, h' s hs]
    exact hf.equivariant s hs T z w⟩

theorem comp_actingPart_strongIncl (s : StrongGroup G n ℓ) (hs : s ∈ weightGroup G n ℓ graded) :
    ρ.comp (actingPart G n ℓ graded) (strongIncl G n ℓ s) = ρ (strongIncl G n ℓ s) := by
  rw [MonoidHom.comp_apply, actingPart_strongIncl hs]

end Plain

variable (X : MixedFactorization S F graded)

theorem isParityRep_rep : IsParityRep R₀ X.rep X.sign :=
  ⟨X.rational, X.sign_sign, X.sign_rep⟩

theorem isHomogeneousFor_diff :
    IsHomogeneousFor S (weightGroup G n ℓ graded) X.rep X.sign X.rep X.sign 1 X.diff :=
  isHomogeneousIf_iff.1 (match graded, X with
    | true, X => X.homogeneous
    | false, X => X.homogeneous.1)

/-- The strict form of a factorization: it has no corrections. -/
def strictObject : MixedFactorization S F graded where
  carrier := (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains X.carrier
  rep := (coindRep S.isAlgebraic X.rep).comp (actingPart G n ℓ graded)
  rational := isRationalRep_comp_actingPart (isRationalRep_coindRep S.isAlgebraic X.rational)
  sign := signC X.sign
  sign_sign := (isParityRep_coindRep S.isAlgebraic (isParityRep_rep X)).sign_sign
  sign_rep h := (isParityRep_coindRep S.isAlgebraic (isParityRep_rep X)).sign_rep _
  diff := Forms.single ∅ (strictDiff X.rational X.sign (isHomogeneousFor_diff X).regular)
  homogeneous := by
    have h := isHomogeneousIf_of_eq (isHomogeneous_strictDiff (isParityRep_rep X)
      (isHomogeneousFor_diff X)) comp_actingPart_strongIncl comp_actingPart_strongIncl
    cases graded with
    | true => exact h
    | false => exact ⟨h, fun g s => map_one (coindRep S.isAlgebraic X.rep)⟩
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl, fun i j hij => by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, show j ≠ 0 by omega],
    fun k h w hw => by
      by_cases hk : k = 0
      · simp [hk]
      · simp_all,
    fun k w hw => by
      by_cases hk : k = 0
      · simp [hk]
      · simp_all,
    fun T hT z k w _ => by simp [Forms.single_apply_ne hT]⟩
  total_total m hm := by
    simp only [totalOp, ce_comp_actingPart]
    exact strictTotal_strictTotal (isParityRep_rep X) (isHomogeneousFor_diff X)
      (fun m => X.total_total m.1 m.2) ⟨m, hm⟩

theorem total_strictObject (m : S.cochains (strictObject X).carrier) :
    (strictObject X).total m.1 =
      (strictTotal (isParityRep_rep X) (isHomogeneousFor_diff X) m).1 := by
  simp only [EquivariantFactorization.total, totalOp]
  exact congrArg (· + _) (ce_comp_actingPart m.1)

/-- The values at the identity, as a map from the strict form. -/
def fromStrict (X : MixedFactorization S F graded) : strictObject X ⟶ X where
  field := valueField
  homogeneous := isHomogeneousIf_of_eq isHomogeneous_valueField comp_actingPart_strongIncl
    fun _ _ => rfl
  comm m hm := (congrArg (S.act _ _ valueField) (total_strictObject X ⟨m, hm⟩)).trans
    (congrArg Subtype.val (LinearMap.congr_fun
      (evalC_comp_strictTotal (isParityRep_rep X) (isHomogeneousFor_diff X)) ⟨m, hm⟩))

/-- A factorization is isomorphic, in the homotopy category, to its strict form, which has no
corrections. -/
theorem isIso_fromStrict (X : MixedFactorization S F graded) :
    IsIso ((CategoryTheory.Quotient.functor
      (EquivariantFactorization.homotopicOf graded)).map (fromStrict X)) := by
  have h := isParityRep_rep X
  have hd := isHomogeneousFor_diff X
  have h' := isParityRep_coindRep (n := n) (ℓ := ℓ) S.isAlgebraic h
  obtain ⟨N, Φ, h₀, hN, hΦ, hρΦ, -, hdΦ⟩ := X.filtered
  obtain ⟨u, k, hu, hk, hq, hcomm, hhom⟩ :=
    strict_equivalence h hd (fun m => X.total_total m.1 m.2) h₀ hN hΦ hρΦ hdΦ
  obtain ⟨f, hf, hfu⟩ := hu.exists_field h h'
  obtain ⟨κ, hκ, hκk⟩ := hk.exists_field h' h'
  let i : X ⟶ strictObject X :=
    { field := f
      homogeneous := isHomogeneousIf_of_eq hf (fun _ _ => rfl) comp_actingPart_strongIncl
      comm := fun m hm => (hfu (totalC h.rational X.sign hd.regular ⟨m, hm⟩)).trans
        ((congrArg Subtype.val (hcomm ⟨m, hm⟩)).trans ((total_strictObject X _).symm.trans
          (congrArg (strictObject X).total (hfu ⟨m, hm⟩).symm))) }
  have hiq : EquivariantFactorization.homotopicOf graded (i ≫ fromStrict X) (𝟙 X) := by
    refine ⟨0, IsHomogeneousIf.zero _, fun m hm => ?_⟩
    have e₁ : S.act X.sign X.sign (i ≫ fromStrict X).field m = m :=
      (act_compField h'.sign_sign (fromStrict X).field i.field m).trans
        ((congrArg (S.act (signC X.sign) X.sign valueField) (hfu ⟨m, hm⟩)).trans
          (congrArg Subtype.val (hq ⟨m, hm⟩)))
    have e₂ : S.act X.sign X.sign (EquivariantFactorization.Hom.field (𝟙 X)) m = m :=
      act_idField X.sign_sign m
    rw [sub_act, e₁, e₂, sub_self, zero_act, zero_act, EquivariantFactorization.total_zero,
      add_zero]
  have hqi : EquivariantFactorization.homotopicOf graded (𝟙 (strictObject X))
      (fromStrict X ≫ i) := by
    refine ⟨κ, isHomogeneousIf_of_eq hκ comp_actingPart_strongIncl comp_actingPart_strongIncl,
      fun m hm => ?_⟩
    have e₁ : S.act (signC X.sign) (signC X.sign) (fromStrict X ≫ i).field m =
        (u (evalC S X.sign ⟨m, hm⟩)).1 :=
      (act_compField X.sign_sign i.field (fromStrict X).field m).trans
        (hfu (evalC S X.sign ⟨m, hm⟩))
    have e₂ : S.act (signC X.sign) (signC X.sign)
        (EquivariantFactorization.Hom.field (𝟙 (strictObject X))) m = m :=
      act_idField h'.sign_sign m
    refine (sub_act _ _ m).trans ((congrArg₂ (· - ·) e₂ e₁).trans
      ((congrArg Subtype.val (hhom ⟨m, hm⟩)).trans (congrArg₂ (· + ·) ?_ ?_)))
    · exact (total_strictObject X (k ⟨m, hm⟩)).symm.trans
        (congrArg (strictObject X).total (hκk ⟨m, hm⟩).symm)
    · exact (hκk (strictTotal h hd ⟨m, hm⟩)).symm.trans
        (congrArg (S.act _ _ κ) (total_strictObject X ⟨m, hm⟩).symm)
  refine ⟨(CategoryTheory.Quotient.functor _).map i, ?_, ?_⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Quotient.sound _ hqi]
    exact CategoryTheory.Functor.map_id _ _
  · rw [← Functor.map_comp, CategoryTheory.Quotient.sound _ hiq]
    exact CategoryTheory.Functor.map_id _ X

end FurtherTheory.EquivariantSplitting
