/-
Completed descent for the filtration that ends after one step.
-/
import Canon.Lemmas.FieldTheory.Prefactorization.CechComplex
import Canon.Lemmas.FieldTheory.QuasiIsoOfFamilies
import Canon.Lemmas.FurtherNotions.CompletedDescent.FilteredSum
import Canon.Lemmas.FurtherNotions.CompletedDescent.Transport

/-!
# Completed descent for the filtration that ends after one step

For the filtration that ends after one step the completed direct sums are the plain ones, and
descent with completed direct sums is descent in the derived sense: for every Weiss cover of an open
the total complex of the Čech double complex is quasi-isomorphic to the complex of the open.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_iff_quasiIso`
-/

open CategoryTheory Limits TopologicalSpace

universe u w

attribute [local instance] ComplexShape.totalDownUp

/-- A complex of elements is isomorphic to itself. -/
theorem IsComplexIso.refl {A : Type*} [AddCommGroup A] {D : ℤ → Set A} {d : ℤ → A → A}
    (h : IsComplexOn D d) : IsComplexIso D d D d fun _ => AddMonoidHom.id A where
  bijOn _ := Set.bijOn_id _
  zero_mem := h.zero_mem
  sub_mem := h.sub_mem
  d_mem := h.d_mem
  map_d _ _ _ := rfl

/-- A map between complexes of elements that are zero is a quasi-isomorphism. -/
theorem IsQuasiIsoOn.of_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C : ℤ → Set A}
    {dC : ℤ → A → A} {D : ℤ → Set B} {dD : ℤ → B → B} {f : A → B} (hC : ∀ m, C m = {0})
    (hD : ∀ m, D m = {0}) (hdC : ∀ m, dC m 0 = 0) (hdD : ∀ m, dD m 0 = 0) (hf : f 0 = 0) :
    IsQuasiIsoOn C dC D dD f := by
  constructor
  · constructor <;> simp [hC, hdC]
  · constructor <;> simp [hD, hdD]
  all_goals simp [hC, hD, hdC, hdD, hf]

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{w} R X) {ι : Type w} (V : ι → Opens X)

/-- The filtration that ends after one step. -/
abbrev oneStep (k : ℕ) (U : Opens X) (p : ℤ) : Set ((F.obj U).X p) :=
  {x | k = 0 ∨ x = 0}

/-- The filtration that ends after one step is complete. -/
theorem isCompleteFiltration_oneStep : IsCompleteFiltration F (oneStep F) where
  zero _ _ := Set.eq_univ_of_forall fun _ => Or.inl rfl
  succ_subset k _ _ := fun _ h => Or.inr (h.resolve_left (Nat.succ_ne_zero k))
  exists_submodule k U p := by
    obtain rfl | hk := eq_or_ne k 0
    · exact ⟨⊤, by simp [oneStep]⟩
    · exact ⟨⊥, by simp [oneStep, hk]⟩
  d_mem k U p a h := h.imp_right fun h => by rw [h, map_zero]
  mul_mem hU hV h p q r hr j k a ha b hb := by
    rcases ha with rfl | rfl
    · exact hb.imp (by simp) fun h => by rw [h, map_zero]
    · exact Or.inr (by simp)
  eq_zero U p a h := (h 1).resolve_left one_ne_zero
  exists_limit U p a h := ⟨a 1, fun k => by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      refine Or.inr ?_
      obtain rfl | hk := eq_or_ne k 0
      · exact sub_self _
      · rw [← sub_sub_sub_cancel_right _ _ (a k), ih.resolve_left hk, (h k).resolve_left hk,
          sub_zero]⟩

variable {F} in
/-- Sums of finite families for the filtration that ends after one step. -/
theorem filteredSum_oneStep {U : Opens X} {p : ℤ} {κ : Type*} {f : κ → (F.obj U).X p}
    (hf : {j | f j ≠ 0}.Finite) : filteredSum (fun k => oneStep F k U p) f = ∑ᶠ j, f j :=
  filteredSum_eq (fun k => ((isCompleteFiltration_oneStep F).exists_submodule k U p).imp'
    Submodule.toAddSubgroup fun _ h => h)
    (fun a h => (isCompleteFiltration_oneStep F).eq_zero U p a h) fun k =>
      ⟨hf.toFinset, fun t ht => Or.inr (by
        rw [finsum_eq_sum_of_support_subset _ (s := t)
          fun j hj => ht (hf.mem_toFinset.2 hj), sub_self])⟩

/-- The elements on the intersections of members that an element of the total complex of the Čech
double complex consists of. -/
noncomputable def ofTotal (m : ℤ) :
    (F.cechTotal V).X m →+ CechFamily F V where
  toFun x p i q := ((F.cechComplex V).totalπ p q m ≫ (F.cechπ i).f q) x
  map_zero' := funext fun _ => funext fun _ => funext fun _ => map_zero _
  map_add' x y := funext fun _ => funext fun _ => funext fun _ => map_add _ x y

/-- The elements of the total complex with one entry, on a given intersection of members. -/
noncomputable def toTotal {p : ℕ} {q m : ℤ} (h : q = m + p) (i : Fin (p + 1) → ι) :
    (F.obj (⨅ j, V (i j))).X q ⟶ (F.cechTotal V).X m :=
  (F.cechι i).f q ≫ (F.cechComplex V).ιTotal (ComplexShape.up ℤ) p q m
    (HomologicalComplex₂.π_down_up.2 h)

variable {F V}

/-- The entry of an element with one entry. -/
theorem ofTotal_toTotal {p : ℕ} {q m : ℤ} (h : q = m + p) (i : Fin (p + 1) → ι)
    (y : (F.obj (⨅ j, V (i j))).X q) : ofTotal F V m (toTotal F V h i y) p i q = y := by
  have h1 : toTotal F V h i ≫ (F.cechComplex V).totalπ p q m ≫ (F.cechπ i).f q = 𝟙 _ := by
    rw [toTotal, Category.assoc, HomologicalComplex₂.ιTotal_totalπ_assoc,
      ← HomologicalComplex.comp_f, F.cechι_cechπ, HomologicalComplex.id_f]
  exact ConcreteCategory.congr_hom h1 y

/-- The other entries of an element with one entry are zero. -/
theorem ofTotal_toTotal_of_ne {p p' : ℕ} {q q' m : ℤ} (h : q = m + p) (i : Fin (p + 1) → ι)
    (i' : Fin (p' + 1) → ι) (y : (F.obj (⨅ j, V (i j))).X q)
    (hi : ¬((⟨p', i'⟩ : Σ p : ℕ, Fin (p + 1) → ι) = ⟨p, i⟩ ∧ q' = q)) :
    ofTotal F V m (toTotal F V h i y) p' i' q' = 0 := by
  have h1 : toTotal F V h i ≫ (F.cechComplex V).totalπ p' q' m ≫ (F.cechπ i').f q' = 0 := by
    rw [toTotal, Category.assoc]
    by_cases hp : p = p' ∧ q = q'
    · obtain ⟨rfl, rfl⟩ := hp
      rw [HomologicalComplex₂.ιTotal_totalπ_assoc, ← HomologicalComplex.comp_f,
        F.cechι_cechπ_of_ne (by rintro rfl; exact hi ⟨rfl, rfl⟩), HomologicalComplex.zero_f]
    · rw [HomologicalComplex₂.ιTotal_totalπ_of_ne_assoc _ _ hp, zero_comp, comp_zero]
  exact ConcreteCategory.congr_hom h1 y

/-- Induction on the elements of the total complex. -/
theorem total_induction {m : ℤ} {P : (F.cechTotal V).X m → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (map : ∀ (p : ℕ) (q : ℤ) (h : q = m + p) (i : Fin (p + 1) → ι) (y : (F.obj (⨅ j, V (i j))).X q),
      P (toTotal F V h i y))
    (x : (F.cechTotal V).X m) : P x :=
  F.cechTotal_induction zero add
    (fun p q h i y => map p q (HomologicalComplex₂.π_down_up.1 h) i y) x

/-- An element of the total complex has finitely many entries. -/
theorem finite_ofTotal {m : ℤ} (x : (F.cechTotal V).X m) :
    {σ : Σ p : ℕ, Fin (p + 1) → ι | ofTotal F V m x σ.1 σ.2 ≠ 0}.Finite := by
  refine total_induction (P := fun x => {σ : Σ p : ℕ, Fin (p + 1) → ι |
    ofTotal F V m x σ.1 σ.2 ≠ 0}.Finite) ?_ (fun x y hx hy => ?_) (fun p q h i y => ?_) x
  · refine Set.finite_empty.subset fun σ hσ => hσ ?_
    rw [map_zero]
    rfl
  · refine (hx.union hy).subset fun σ hσ => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hσ (by rw [map_add, Pi.add_apply, Pi.add_apply, hcon.1, hcon.2, add_zero])
  · refine (Set.finite_singleton ⟨p, i⟩).subset fun σ hσ => ?_
    by_contra hcon
    exact hσ (funext fun q' => ofTotal_toTotal_of_ne h i σ.2 y fun e => hcon e.1)

/-- An element of the total complex is the sum of its entries. -/
theorem finsum_toTotal {m : ℤ} (x : (F.cechTotal V).X m) :
    ∑ᶠ σ : Σ p : ℕ, Fin (p + 1) → ι,
      toTotal F V (m := m) rfl σ.2 (ofTotal F V m x σ.1 σ.2 (m + σ.1)) = x := by
  have hfin (x : (F.cechTotal V).X m) :
      (Function.support fun σ : Σ p : ℕ, Fin (p + 1) → ι =>
        toTotal F V (m := m) rfl σ.2 (ofTotal F V m x σ.1 σ.2 (m + σ.1))).Finite :=
    (finite_ofTotal x).subset fun σ hσ h => hσ (by
      dsimp only
      rw [h]
      exact map_zero _)
  refine total_induction (P := fun x => ∑ᶠ σ : Σ p : ℕ, Fin (p + 1) → ι,
      toTotal F V (m := m) rfl σ.2 (ofTotal F V m x σ.1 σ.2 (m + σ.1)) = x) ?_
    (fun x y hx hy => ?_) (fun p q h i y => ?_) x
  · exact finsum_eq_zero_of_forall_eq_zero fun σ => by
      rw [map_zero]
      exact map_zero _
  · refine Eq.trans ?_ (congrArg₂ (· + ·) hx hy)
    rw [← finsum_add_distrib (hfin x) (hfin y)]
    refine finsum_congr fun σ => ?_
    rw [map_add]
    exact map_add _ _ _
  · subst h
    rw [finsum_eq_single _ ⟨p, i⟩ fun σ hσ => ?_]
    · rw [ofTotal_toTotal]
    · rw [ofTotal_toTotal_of_ne _ i σ.2 y fun e => hσ e.1, map_zero]

/-- An element of the total complex is determined by its entries. -/
theorem ofTotal_injective (m : ℤ) : Function.Injective (ofTotal F V m) := fun x y h => by
  rw [← finsum_toTotal x, h, finsum_toTotal]

/-- The families on the intersections that come from the total complex are the elements of the
completed Čech complex for the filtration that ends after one step. -/
theorem range_ofTotal (m : ℤ) :
    Set.range (ofTotal F V m) = {c | IsCompletedCechCochain F (oneStep F) V m c} := by
  refine Set.Subset.antisymm ?_ fun c hc => ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨fun p i q hq => ?_, fun k => (finite_ofTotal x).subset fun σ hσ h => hσ (Or.inr ?_)⟩
    · have h1 : (F.cechComplex V).totalπ p q m ≫ (F.cechπ i).f q = 0 := by
        rw [HomologicalComplex₂.totalπ_eq_zero _ hq, zero_comp]
      exact ConcreteCategory.congr_hom h1 x
    · rw [h]
      rfl
  · refine ⟨∑ σ ∈ (hc.2 1).toFinset, toTotal F V (m := m) rfl σ.2 (c σ.1 σ.2 (m + σ.1)),
      funext fun p => funext fun i => funext fun q => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    by_cases hq : q = m + p
    · subst hq
      rw [Finset.sum_eq_single ⟨p, i⟩
        (fun σ _ hσ => ofTotal_toTotal_of_ne _ _ _ _ fun e => hσ e.1.symm) fun h => ?_]
      · exact ofTotal_toTotal _ _ _
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
        rw [h.resolve_left one_ne_zero, map_zero, map_zero]
        rfl
    · rw [hc.1 p i q hq]
      exact Finset.sum_eq_zero fun σ _ => ofTotal_toTotal_of_ne _ _ _ _ fun e => hq
        (e.2.trans (congrArg (fun τ : Σ p : ℕ, Fin (p + 1) → ι => m + (τ.1 : ℤ)) e.1.symm))

/-- An element of a column has finitely many entries. -/
theorem finite_cechπ {p : ℕ} {q : ℤ} (z : ((F.cechComplex V).X p).X q) :
    {i : Fin (p + 1) → ι | (F.cechπ i).f q z ≠ 0}.Finite := by
  refine F.cechComplex_induction (P := fun z => {i : Fin (p + 1) → ι |
    (F.cechπ i).f q z ≠ 0}.Finite) ?_ (fun x y hx hy => ?_) (fun i y => ?_) z
  · exact Set.finite_empty.subset fun i hi => hi (map_zero _)
  · refine (hx.union hy).subset fun i hi => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hi (by rw [map_add, hcon.1, hcon.2, add_zero])
  · refine (Set.finite_singleton i).subset fun i' hi => ?_
    by_contra hcon
    exact hi (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (F.cechι_cechπ_of_ne (Ne.symm hcon)) q) y)

/-- The members that can be added to given ones in a given place so that an element has an entry
there are finitely many. -/
theorem finite_insertNth {p : ℕ} {q : ℤ} (z : ((F.cechComplex V).X (p + 1)).X q) (r : Fin (p + 2))
    (i : Fin (p + 1) → ι) : (Function.support fun j =>
      (F.extend (iInf_insertNth_le r j i)).f q
        ((F.cechπ (Fin.insertNth (α := fun _ => ι) r j i)).f q z)).Finite :=
  ((finite_cechπ z).preimage (f := fun j => Fin.insertNth (α := fun _ => ι) r j i)
    fun j _ j' _ h => by simpa using congrFun h r).subset fun j hj h => hj (by
      dsimp only
      rw [h, map_zero])

/-- The entries of the differential of an element of a column: for each place, the sum over the
members that can be added there. -/
theorem cechπ_d {p : ℕ} {q : ℤ} (z : ((F.cechComplex V).X (p + 1)).X q) (i : Fin (p + 1) → ι) :
    (F.cechπ i).f q (((F.cechComplex V).d (p + 1) p).f q z) =
      ∑ r : Fin (p + 2), (r : ℤ).negOnePow • ∑ᶠ j : ι, (F.extend (iInf_insertNth_le r j i)).f q
        ((F.cechπ (Fin.insertNth (α := fun _ => ι) r j i)).f q z) := by
  refine F.cechComplex_induction (P := fun z =>
    (F.cechπ i).f q (((F.cechComplex V).d (p + 1) p).f q z) =
      ∑ r : Fin (p + 2), (r : ℤ).negOnePow • ∑ᶠ j : ι, (F.extend (iInf_insertNth_le r j i)).f q
        ((F.cechπ (Fin.insertNth (α := fun _ => ι) r j i)).f q z)) ?_ (fun x y hx hy => ?_)
    (fun i₀ y => ?_) z
  · simp
  · rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← smul_add, ← finsum_add_distrib (finite_insertNth x r i) (finite_insertNth y r i)]
    simp only [map_add]
  · let ev : (F.obj (⨅ j, V (i₀ j)) ⟶ F.obj (⨅ j, V (i j))) →+ (F.obj (⨅ j, V (i j))).X q :=
      { toFun φ := φ.f q y
        map_zero' := rfl
        map_add' _ _ := rfl }
    have h1 : F.cechι i₀ ≫ (F.cechComplex V).d (p + 1) p ≫ F.cechπ i =
        ∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
          (F.extend (le_iInf fun j => iInf_le (fun j => V (i₀ j)) (r.succAbove j)) ≫
            F.cechι (i₀ ∘ r.succAbove)) ≫ F.cechπ i := by
      rw [← Category.assoc, F.cechι_d, Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp]
    have h2 := congrArg ev h1
    rw [map_sum] at h2
    refine Eq.trans h2 (Finset.sum_congr rfl fun r _ => ?_)
    rw [map_zsmul, Units.smul_def, Int.coe_negOnePow_natCast]
    congr 1
    have h3 (i' : Fin (p + 2) → ι) (h : i' = i₀) (hle) : (F.extend (V := ⨅ j, V (i j)) hle).f q
        ((F.cechπ i').f q ((F.cechι i₀).f q y)) = (F.extend (h ▸ hle)).f q y := by
      subst h
      exact congrArg _ (ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (F.cechι_cechπ i') q) y)
    have h0 (i' : Fin (p + 2) → ι) (h : i' ≠ i₀) (hle) : (F.extend (V := ⨅ j, V (i j)) hle).f q
        ((F.cechπ i').f q ((F.cechι i₀).f q y)) = 0 :=
      (congrArg _ (ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (F.cechι_cechπ_of_ne h.symm) q) y)).trans (map_zero _)
    by_cases hi : i₀ ∘ r.succAbove = i
    · subst hi
      rw [finsum_eq_single _ (i₀ r) fun j hj => h0 _ (fun h => hj ?_) _,
        h3 (Fin.insertNth r (i₀ r) (i₀ ∘ r.succAbove)) (Fin.insertNth_self_removeNth r i₀),
        Category.assoc, F.cechι_cechπ]
      · rfl
      · rw [← h, Fin.insertNth_apply_same]
    · rw [Category.assoc, F.cechι_cechπ_of_ne hi, comp_zero, map_zero]
      refine (finsum_eq_zero_of_forall_eq_zero fun j => h0 _ (fun h => hi ?_) _).symm
      rw [← h]
      funext a
      exact Fin.insertNth_apply_succAbove _ _ _ _

/-- The total complex of the Čech double complex is the completed Čech complex for the filtration
that ends after one step. -/
theorem isComplexIso_ofTotal : IsComplexIso
    (CochainComplex.familiesOn (F.cechTotal V))
    (CochainComplex.familiesD (F.cechTotal V))
    (fun m => {c | IsCompletedCechCochain F (oneStep F) V m c}) (cechDifferential F (oneStep F) V)
    fun m => (ofTotal F V m).comp (Pi.evalAddMonoidHom
      (fun q => (F.cechTotal V).X q) m) where
  bijOn m := by
    rw [← range_ofTotal]
    refine ⟨fun b _ => ⟨b m, rfl⟩, fun a ha b hb h => ?_, ?_⟩
    · exact CochainComplex.familiesOn_ext ha hb (ofTotal_injective m h)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨b, hb, rfl⟩ := CochainComplex.exists_mem_familiesOn x
      exact ⟨b, hb, rfl⟩
  zero_mem := (CochainComplex.isComplexOn_families _).zero_mem
  sub_mem := (CochainComplex.isComplexOn_families _).sub_mem
  d_mem := (CochainComplex.isComplexOn_families _).d_mem
  map_d m b _ := funext fun p => funext fun i => funext fun q => by
    have h1 : (F.cechTotal V).d m (m + 1) ≫
        (F.cechComplex V).totalπ p q (m + 1) ≫ (F.cechπ i).f q =
        ((F.cechComplex V).totalπ p (q - 1) m ≫ (F.cechπ i).f (q - 1)) ≫
          (F.obj (⨅ j, V (i j))).d (q - 1) q + m.negOnePow •
            (F.cechComplex V).totalπ (p + 1) q m ≫ ((F.cechComplex V).d (p + 1) p).f q ≫
              (F.cechπ i).f q := by
      rw [← Category.assoc, HomologicalComplex₂.total_d_totalπ _ rfl p (sub_add_cancel q 1),
        Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
        Category.assoc, (F.cechπ i).comm]
    refine (congrArg (fun x => ofTotal F V (m + 1) x p i q)
      (CochainComplex.familiesD_apply b rfl m)).trans
      ((ConcreteCategory.congr_hom h1 (b m)).trans ?_)
    refine congrArg₂ (· + ·) rfl (congrArg (m.negOnePow • ·)
      ((cechπ_d ((F.cechComplex V).totalπ (p + 1) q m (b m)) i).trans
        (Finset.sum_congr rfl fun r _ => congrArg _ ?_)))
    exact (filteredSum_oneStep (finite_insertNth _ r i)).symm

/-- An element of the total complex has finitely many entries on single members. -/
theorem finite_single {U : Opens X} (hV : ∀ i, V i ≤ U) {m : ℤ}
    (x : (F.cechTotal V).X m) : (Function.support fun j : ι =>
      (F.extend ((iInf_le (fun _ : Fin 1 => V j) 0).trans (hV j))).f m
        (ofTotal F V m x 0 (fun _ => j) m)).Finite :=
  ((finite_ofTotal x).preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
    fun j _ j' _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0).subset fun j hj h => hj (by
      dsimp only at h ⊢
      rw [h]
      exact map_zero _)

/-- The map of the total complex to the complex of an open that contains all members is the sum over
the single members. -/
theorem cechTotalDesc_apply {U : Opens X} (hV : ∀ i, V i ≤ U) {m : ℤ}
    (x : (F.cechTotal V).X m) :
    (F.cechTotalDesc hV).f m x = ∑ᶠ j : ι, (F.extend ((iInf_le (fun _ : Fin 1 => V j) 0).trans
      (hV j))).f m (ofTotal F V m x 0 (fun _ => j) m) := by
  refine total_induction (P := fun x => (F.cechTotalDesc hV).f m x =
    ∑ᶠ j : ι, (F.extend ((iInf_le (fun _ : Fin 1 => V j) 0).trans (hV j))).f m
      (ofTotal F V m x 0 (fun _ => j) m)) ?_ (fun x y hx hy => ?_) (fun p q h i y => ?_) x
  · rw [map_zero]
    exact (finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [map_zero]
      exact map_zero _).symm
  · rw [map_add, hx, hy, ← finsum_add_distrib (finite_single hV x) (finite_single hV y)]
    refine finsum_congr fun j => ?_
    rw [map_add]
    exact (map_add _ _ _).symm
  · match p with
    | 0 =>
      obtain rfl : q = m := by simpa using h
      have h1 : toTotal F V h i ≫ (F.cechTotalDesc hV).f q = (F.extend
          ((iInf_le (fun j => V (i j)) 0).trans (hV (i 0)))).f q := by
        rw [toTotal, _root_.PrefactorizationAlgebra.cechTotalDesc, Category.assoc,
          HomologicalComplex₂.ιTotal_totalColumnDesc_zero, ← HomologicalComplex.comp_f,
          F.cechι_cechDesc]
      have h2 (i' : Fin 1 → ι) (hi : i' = i) (hle) : (F.extend (V := U) hle).f q
          (ofTotal F V q (toTotal F V h i y) 0 i' q) = (F.extend (hi ▸ hle)).f q y := by
        subst hi
        rw [ofTotal_toTotal]
      refine (ConcreteCategory.congr_hom h1 y).trans
        ((finsum_eq_single _ (i 0) fun j hj => ?_).trans (h2 (fun _ => i 0) ?_ _)).symm
      · rw [ofTotal_toTotal_of_ne h i (fun _ : Fin 1 => j) y fun e => hj
          (congrFun (eq_of_heq (Sigma.mk.inj e.1).2) 0)]
        exact map_zero _
      · exact funext fun a => congrArg i (Subsingleton.elim (α := Fin 1) _ _)
    | p + 1 =>
      have h1 : toTotal F V h i ≫ (F.cechTotalDesc hV).f m = 0 := by
        rw [toTotal, _root_.PrefactorizationAlgebra.cechTotalDesc, Category.assoc,
          HomologicalComplex₂.ιTotal_totalColumnDesc_succ, comp_zero]
      refine (ConcreteCategory.congr_hom h1 y).trans
        (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
      rw [ofTotal_toTotal_of_ne h i (fun _ : Fin 1 => j) y fun e => by simpa using e.1]
      exact map_zero _

/-- For the filtration that ends after one step the map of the completed Čech complex of a family of
opens is a quasi-isomorphism if and only if that of the Čech double complex is. -/
theorem isQuasiIsoOn_iff_quasiIso {U : Opens X} (hV : ∀ i, V i ≤ U) :
    IsQuasiIsoOn (fun m => {c | IsCompletedCechCochain F (oneStep F) V m c})
        (cechDifferential F (oneStep F) V)
        (CochainComplex.familiesOn (F.obj U)) (CochainComplex.familiesD (F.obj U))
        (cechAugmentation F (oneStep F) V hV) ↔
      QuasiIso (F.cechTotalDesc hV) := by
  have hφ (m : ℤ) (b : ∀ q, (F.cechTotal V).X q)
      (hb : b ∈ CochainComplex.familiesOn (F.cechTotal V) m) :
      (fun q => (F.cechTotalDesc hV).f q (b q)) =
        cechAugmentation F (oneStep F) V hV (ofTotal F V m (b m)) := by
    funext q
    obtain rfl | hq := eq_or_ne q m
    · exact (cechTotalDesc_apply hV (b q)).trans (filteredSum_oneStep (finite_single hV (b q))).symm
    · have h0 (j : ι) : (F.extend ((iInf_le (fun _ : Fin 1 => V j) 0).trans (hV j))).f q
          (ofTotal F V m (b m) 0 (fun _ => j) q) = 0 := by
        have := (range_ofTotal (F := F) (V := V) m).subset ⟨b m, rfl⟩
        rw [this.1 0 _ q (by simpa using hq)]
        exact map_zero _
      exact ((congrArg _ (hb q hq)).trans (map_zero _)).trans ((filteredSum_oneStep
        (Set.finite_empty.subset fun j hj => hj (h0 j))).trans
          (finsum_eq_zero_of_forall_eq_zero h0)).symm
  have hU := IsComplexIso.refl (CochainComplex.isComplexOn_families (F.obj U))
  rw [← isQuasiIsoOn_families_iff]
  exact ⟨fun h => h.of_isComplexIso isComplexIso_ofTotal hU fun m b hb =>
    ⟨fun q hq => (congrArg _ (hb q hq)).trans (map_zero _), hφ m b hb⟩,
    fun h => h.map_isComplexIso isComplexIso_ofTotal hU hφ⟩

variable (F) in
/-- **Descent for the filtration that ends after one step is derived descent.** For this filtration
`SatisfiesCompletedWeissDescent` says that for every Weiss cover of an open `U` the map of the total
complex of the Čech double complex to the complex of `U` is a quasi-isomorphism. -/
theorem satisfiesCompletedWeissDescent_iff_quasiIso :
    SatisfiesCompletedWeissDescent F (fun k _ _ => {x | k = 0 ∨ x = 0}) ↔
      ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V),
        QuasiIso (F.cechTotalDesc hV.1 : F.cechTotal V ⟶ F.obj U) := by
  have hC {ι : Type w} (V : ι → Opens X) :
      (fun m => {c | IsCompletedCechCochain F (oneStep F) V m c ∧
        ∀ p i q, c p i q ∈ oneStep F 0 _ q}) =
      fun m => {c | IsCompletedCechCochain F (oneStep F) V m c} :=
    funext fun m => Set.ext fun c => and_iff_left fun p i q => Or.inl rfl
  have hD (U : Opens X) : (fun m => {b : ∀ q, (F.obj U).X q | (∀ q, q ≠ m → b q = 0) ∧
      ∀ q, b q ∈ oneStep F 0 U q}) = CochainComplex.familiesOn (F.obj U) :=
    funext fun m => Set.ext fun b => and_iff_left fun q => Or.inl rfl
  refine ⟨fun h U ι V hV => (isQuasiIsoOn_iff_quasiIso hV.1).1 ?_,
    fun h => ⟨isCompleteFiltration_oneStep F, fun U ι V hV k => ?_⟩⟩
  · rw [← hC, ← hD]
    exact h.2 U ι V hV 0
  · have h1 := (isQuasiIsoOn_iff_quasiIso hV.1).2 (h U ι V hV)
    match k with
    | 0 =>
      rw [← hC, ← hD] at h1
      exact h1
    | k + 1 =>
      refine IsQuasiIsoOn.of_eq_zero (fun m => Set.ext fun c => ⟨fun hc => ?_, ?_⟩)
        (fun m => Set.ext fun b => ⟨fun hb => ?_, ?_⟩) h1.source.map_zero h1.target.map_zero
        (by simpa using h1.map_sub 0 0 (h1.source.zero_mem 0) 0 (h1.source.zero_mem 0))
      · exact funext fun p => funext fun i => funext fun q =>
          (hc.2 p i q).resolve_left (Nat.succ_ne_zero k)
      · rintro rfl
        exact ⟨h1.source.zero_mem m, fun _ _ _ => Or.inr rfl⟩
      · exact funext fun q => (hb.2 q).resolve_left (Nat.succ_ne_zero k)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ => Or.inr rfl⟩

end FurtherNotions.PrefactorizationAlgebra
