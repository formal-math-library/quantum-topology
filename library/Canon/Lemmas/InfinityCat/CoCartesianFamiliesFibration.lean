import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# CoCartesian families form a coCartesian fibration

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `g : P ⊗ Z ⟶ S`.  The
sections of `q` over `g` that are coCartesian in the direction of `P` form a coCartesian
fibration over `Z`, whose coCartesian edges are the families of coCartesian edges (Lurie,
*Higher topos theory*, Proposition 3.1.2.1).  Horns of families are filled by transport along the
retraction of `Δ[1] ⊗ Δ[n]` onto `Δ[n]`.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_family_horn_filler`
* `InfinityCat.innerFibration_familiesProj`
* `InfinityCat.IsCoCartesianFibration.isCoCartesianFibration_familiesProj`
* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_familiesProj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The retraction of `Δ[1] ⊗ Δ[n]` onto `Δ[n]` that moves the vertex `(0, 1)` to `0`. -/
def initialRetraction (n : ℕ) : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] :=
  mapOfPair ⟨fun x => if x.1 = 0 ∧ x.2 = 1 then 0 else x.2, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · obtain ⟨hy₁, hy₂⟩ := hy
      have hx₁ : x.1 = 0 := le_antisymm (h.1.trans hy₁.le) (Fin.zero_le _)
      have hx₂ : x.2 ≤ 1 := h.2.trans hy₂.le
      rcases eq_or_ne x.2 1 with h1 | h1
      · exact absurd ⟨hx₁, h1⟩ hx
      · rw [Fin.le_def] at hx₂ ⊢
        have : x.2.val ≠ 1 := fun e => h1 (Fin.ext (e.trans (Fin.val_one _).symm))
        have h0' : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl
        have h1' : ((1 : Fin (n + 3)) : ℕ) = 1 := Fin.val_one _
        omega
    · exact h.2⟩

/-- The retraction, evaluated on vertices. -/
theorem asOrderHom_initialRetraction (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 2] : SSet.{u}).obj d) (l : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((initialRetraction n).app d (t, y)) l =
      if stdSimplex.asOrderHom t l = 0 ∧ stdSimplex.asOrderHom y l = 1 then 0
      else stdSimplex.asOrderHom y l :=
  rfl

/-- The retraction maps the cylinder over the horn into the horn. -/
theorem initialRetraction_mem_horn (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj d) {y : (Δ[n + 2] : SSet.{u}).obj d}
    (hy : y ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d) :
    (initialRetraction n).app d (t, y) ∈
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hy ⊢
  obtain ⟨i, hi⟩ := hy
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hi ⊢
  refine ⟨i, fun l hl => ?_, hi.2⟩
  rw [asOrderHom_initialRetraction] at hl
  split_ifs at hl
  · exact hi.2 hl.symm
  · exact hi.1 l hl

/-- The retraction maps the cylinder at the vertex `0` of `Δ[1]` into the horn. -/
theorem initialRetraction_zero_mem_horn (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj d) (ht : ∀ l, stdSimplex.asOrderHom t l = 0)
    (y : (Δ[n + 2] : SSet.{u}).obj d) :
    (initialRetraction n).app d (t, y) ∈
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  refine ⟨1, ?_⟩
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
  refine ⟨fun l hl => ?_, by simp⟩
  rw [asOrderHom_initialRetraction] at hl
  split_ifs at hl with h
  · simp at hl
  · exact h ⟨ht l, hl⟩

/-- All vertices of a standard simplex lie in its horn at `0`, in dimension at least two. -/
theorem vertex_mem_horn (n : ℕ) (y : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    y ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  rw [mem_horn_iff]
  intro h
  have hcard : ∀ i, i = stdSimplex.asOrderHom y 0 ∨ i = 0 := fun i => by
    rcases Set.eq_univ_iff_forall.1 h i with ⟨k, rfl⟩ | h'
    · exact Or.inl (congrArg _ (Fin.eq_zero k))
    · exact Or.inr h'
  have h1 : (1 : Fin (n + 3)) = stdSimplex.asOrderHom y 0 :=
    (hcard 1).resolve_right (by simp)
  have h2 : Fin.last (n + 2) = stdSimplex.asOrderHom y 0 :=
    (hcard _).resolve_right (by simp [Fin.ext_iff])
  have := h1.trans h2.symm
  simp [Fin.ext_iff] at this

variable {P X S Z : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- A family of horns whose initial edges are coCartesian has a family of fillers. -/
theorem IsCoCartesianFibration.exists_family_horn_filler (hq : IsCoCartesianFibration q)
    {n : ℕ} (σ₀ : P ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : P ⊗ Δ[n + 2] ⟶ S)
    (hσ₀ : σ₀ ≫ q = P ◁ Λ[n + 2, 0].ι ≫ τ)
    (hedge : ∀ k : P _⦋0⦌, IsCoCartesianEdge q (σ₀.app _ (P.σ 0 k, hornInitialEdge n))) :
    ∃ σ : P ⊗ Δ[n + 2] ⟶ X, P ◁ Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ q = τ := by
  have := hq.1
  let i := P ◁ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b h => Prod.ext (congrArg Prod.fst h :)
      (Subtype.ext (congrArg Prod.snd h :))
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r₀ : (Δ[n + 2] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (lift (SSet.const z) (𝟙 _) ≫ initialRetraction n) (by
      rintro d _ ⟨y, rfl⟩
      exact initialRetraction_zero_mem_horn n _ (fun _ => rfl) y)
  let R : Δ[1] ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ Λ[n + 2, 0].ι ≫ initialRetraction n) (by
      rintro d _ ⟨⟨t, y⟩, rfl⟩
      exact initialRetraction_mem_horn n t y.2)
  let H : Δ[1] ⊗ (P ⊗ Δ[n + 2]) ⟶ S :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ initialRetraction n) ≫ τ
  let g : Δ[1] ⊗ (P ⊗ (Λ[n + 2, 0] : SSet.{u})) ⟶ X :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ R) ≫ σ₀
  have hτ : ∀ d k (y : (Λ[n + 2, 0] : SSet.{u}).obj d),
      q.app d (σ₀.app d (k, y)) = τ.app d (k, y.1) := fun d k y =>
    congrArg (fun φ : P ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ S => φ.app d (k, y)) hσ₀
  obtain ⟨l, hlq, hli, -, -⟩ := hq.exists_transport_of_mono i (P ◁ r₀ ≫ σ₀) H g
    (by ext d ⟨k, y⟩; exact (hτ d k (r₀.app d y)).symm)
    (by ext d ⟨t, k, y⟩; exact hτ d k _)
    (by ext d ⟨k, y⟩; rfl)
    (fun a => by
      obtain ⟨k, y⟩ := a
      have key : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := P ⊗ (Λ[n + 2, 0] : SSet.{u}))
          (k, y)) ≫ g) = σ₀.app _ (P.σ 0 k, R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
            (Λ[n + 2, 0] : SSet.{u}).σ 0 y)) := by
        refine congrArg (σ₀.app _) (Prod.ext ?_ (congrArg (R.app _) (Prod.ext rfl ?_)))
        · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => P.map r.op k) (Subsingleton.elim _ _)
        · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (Λ[n + 2, 0] : SSet.{u}).map r.op y)
            (Subsingleton.elim _ _)
      rw [key]
      by_cases h1 : stdSimplex.asOrderHom y.1 0 = 1
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (Λ[n + 2, 0] : SSet.{u}).σ 0 y) =
            hornInitialEdge n := by
          refine Subtype.ext (CoCartesianCancel.edge_ext ?_ ?_) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans ?_
          · exact if_pos ⟨rfl, h1⟩
          · exact (if_neg fun h => (show (1 : Fin 2) ≠ 0 by decide) h.1).trans h1
        rw [e]
        exact hedge k
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (Λ[n + 2, 0] : SSet.{u}).σ 0 y) =
            (Λ[n + 2, 0] : SSet.{u}).σ 0 y := by
          refine Subtype.ext (CoCartesianCancel.edge_ext ?_ ?_) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun h => h1 h.2)
        rw [e]
        exact (σ_naturality_apply σ₀ 0 ((k, y) : (P ⊗ (Λ[n + 2, 0] : SSet.{u})) _⦋0⦌)).symm ▸
          isCoCartesianEdge_σ hq.1 _)
  let γ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun j => if j = 0 then 0 else 1, fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.trans hb.le) (Fin.zero_le _)) ha
      · exact le_rfl⟩)
  have hs : ∀ d (y : (Δ[n + 2] : SSet.{u}).obj d),
      (initialRetraction n).app d (γ.app d y, y) = y := fun d y =>
    stdSimplex.ext _ _ fun m => by
      change stdSimplex.asOrderHom _ m = stdSimplex.asOrderHom y m
      refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun ⟨h₁, h₂⟩ => ?_)
      have h : stdSimplex.asOrderHom (γ.app d y) m =
          if stdSimplex.asOrderHom y m = 0 then 0 else 1 := rfl
      rw [h, h₂, if_neg (by simp)] at h₁
      simp [Fin.ext_iff] at h₁
  refine ⟨lift (snd _ _ ≫ γ) (𝟙 _) ≫ l, ?_, ?_⟩
  · ext d ⟨k, y⟩
    refine (congrArg (fun φ : Δ[1] ⊗ (P ⊗ (Λ[n + 2, 0] : SSet.{u})) ⟶ X =>
      φ.app d (γ.app d y.1, (k, y))) hli).trans ?_
    exact congrArg (fun w => σ₀.app d (k, w)) (Subtype.ext (hs d y.1))
  · rw [Category.assoc, hlq]
    ext d ⟨k, y⟩
    exact congrArg (fun w => τ.app d (k, w)) (hs d y)

variable {g : P ⊗ Z ⟶ S}

/-- The tautological family over the coCartesian families. -/
noncomputable abbrev familiesMap (q : X ⟶ S) (g : P ⊗ Z ⟶ S) :
    P ⊗ (coCartesianSections q g : SSet.{u}) ⟶ X :=
  MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)

omit [Quasicategory S] in
/-- The tautological family lies over `g`. -/
theorem familiesMap_comp : familiesMap q g ≫ q = P ◁ coCartesianSectionsProj q g ≫ g := by
  have h := uncurry_coCartesianFamilies_comp (𝟙 (coCartesianSections q g : SSet.{u}))
  rwa [Category.id_comp, Category.id_comp] at h

omit [Quasicategory S] in
/-- The family of a map to the coCartesian families, through the tautological one. -/
theorem uncurry_eq_familiesMap {L : SSet.{u}} (k : L ⟶ (coCartesianSections q g : SSet.{u})) :
    MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _) =
      P ◁ k ≫ familiesMap q g :=
  MonoidalClosed.uncurry_natural_left _ _

omit [Quasicategory S] in
/-- The tautological family is coCartesian in the direction of the index. -/
theorem isCoCartesianEdge_familiesMap (e : P _⦋1⦌)
    (z : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q
      ((familiesMap q g).app _ (e, (coCartesianSections q g : SSet.{u}).σ 0 z)) :=
  isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 _) e z

omit [Quasicategory S] in
/-- The projection of coCartesian families is an inner fibration. -/
theorem innerFibration_familiesProj (hq : InnerFibration q) :
    InnerFibration (coCartesianSectionsProj q g) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro a b w
  have hh : HasLiftingProperty (P ◁ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι) q :=
    (innerAnodyneExtensions.whiskerLeft
      (fun _ _ _ hf => hf _ (horn_ι_mem_innerHornInclusions h0 hn))
      P) _ hq.mem
  have sq : CommSq (P ◁ a ≫ familiesMap q g) (P ◁ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι) q
      (P ◁ b ≫ g) := ⟨by
    rw [Category.assoc, familiesMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, w.w]⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, (P ◁ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι) ≫ l =
      P ◁ a ≫ familiesMap q g ∧ l ≫ q = P ◁ b ≫ g := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hvert : ∀ y : (Δ[_] : SSet.{u}) _⦋0⦌,
      y ∈ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun y => by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    by_contra h
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists,
      not_and, not_not] at h
    have key : ∀ j, j = stdSimplex.asOrderHom y 0 ∨ j = i := fun j => by
      by_cases hj : j = stdSimplex.asOrderHom y 0
      · exact Or.inl hj
      · exact Or.inr (h j fun k hk => hj (hk.symm.trans (congrArg _ (Fin.eq_zero k))))
    have e0 := (key 0).resolve_right (ne_of_lt h0)
    have el := (key (Fin.last _)).resolve_right (ne_of_gt hn)
    exact absurd (e0.trans el.symm) (by simp [Fin.ext_iff])
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies l b hl₂ fun e y => by
    have hy : (Δ[_] : SSet.{u}).σ 0 y =
        ((Λ[_, i] : SSet.{u}).σ 0 ⟨y, hvert y⟩).1 := rfl
    rw [hy]
    refine (congrArg (IsCoCartesianEdge q) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app hl₁ (op ⦋1⦌)) ((e, (Λ[_, i] : SSet.{u}).σ 0 ⟨y, hvert y⟩) :
        (P ⊗ (Λ[_, i] : SSet.{u})) _⦋1⦌)).trans
      (congrArg (fun w => (familiesMap q g).app _ (e, w)) (σ_naturality_apply a 0 _)))).mpr ?_
    exact isCoCartesianEdge_familiesMap e _
  refine ⟨⟨h, coCartesianFamilies_hom_ext ?_ ?_, h₂⟩⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, h₁, hl₁, uncurry_eq_familiesMap]
  · rw [Category.assoc, h₂]
    exact w.w.symm

/-- A family of coCartesian edges is a coCartesian edge of the coCartesian families. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_familiesProj (hq : IsCoCartesianFibration q)
    (e : (coCartesianSections q g : SSet.{u}) _⦋1⦌)
    (he : ∀ k : P _⦋0⦌, IsCoCartesianEdge q ((familiesMap q g).app _ (P.σ 0 k, e))) :
    IsCoCartesianEdge (coCartesianSectionsProj q g) e := by
  intro n σ₀ τ hσ₀ hd
  obtain ⟨F, hF, hFq⟩ := hq.exists_family_horn_filler (P ◁ σ₀ ≫ familiesMap q g) (P ◁ τ ≫ g)
    (by
      rw [Category.assoc, familiesMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀])
    fun k => by
      change IsCoCartesianEdge q ((familiesMap q g).app _ (P.σ 0 k, σ₀.app _ (hornInitialEdge n)))
      rw [hd]
      exact he k
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies F τ hFq fun a y => by
    have hy : (Δ[n + 2] : SSet.{u}).σ 0 y =
        ((Λ[n + 2, 0] : SSet.{u}).σ 0 ⟨y, vertex_mem_horn n y⟩).1 := rfl
    rw [hy]
    refine (congrArg (IsCoCartesianEdge q) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app hF (op ⦋1⦌))
        ((a, (Λ[n + 2, 0] : SSet.{u}).σ 0 ⟨y, vertex_mem_horn n y⟩) :
          (P ⊗ (Λ[n + 2, 0] : SSet.{u})) _⦋1⦌)).trans
      (congrArg (fun w => (familiesMap q g).app _ (a, w)) (σ_naturality_apply σ₀ 0 _)))).mpr ?_
    exact isCoCartesianEdge_familiesMap a _
  refine ⟨h, coCartesianFamilies_hom_ext ?_ ?_, h₂⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, h₁, hF, uncurry_eq_familiesMap]
  · rw [Category.assoc, h₂]
    exact hσ₀.symm

/-- An edge of the parameters lifts, from each coCartesian family over its source, to a family of
coCartesian edges. -/
theorem IsCoCartesianFibration.exists_familiesProj_lift (hq : IsCoCartesianFibration q)
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (f : Z _⦋1⦌)
    (hf : Z.δ 1 f = (coCartesianSectionsProj q g).app _ x) :
    ∃ e : (coCartesianSections q g : SSet.{u}) _⦋1⦌,
      (coCartesianSections q g : SSet.{u}).δ 1 e = x ∧ (coCartesianSectionsProj q g).app _ e = f ∧
        ∀ k : P _⦋0⦌, IsCoCartesianEdge q ((familiesMap q g).app _ (P.σ 0 k, e)) := by
  let f' : Δ[1] ⟶ Z := SSet.yonedaEquiv.symm f
  let a : P ⟶ X := lift (𝟙 P) (SSet.const x) ≫ familiesMap q g
  let v₀ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := stdSimplex.δ 1
  have hf₀ : v₀ ≫ f' = SSet.yonedaEquiv.symm ((coCartesianSectionsProj q g).app _ x) := by
    rw [← hf]
    exact stdSimplex.δ_comp_yonedaEquiv_symm f 1
  obtain ⟨G, hGq, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy a (P ◁ f' ≫ g) (by
    ext d k
    refine Eq.trans ?_ (congrArg (fun φ : P ⊗ (coCartesianSections q g : SSet.{u}) ⟶ S =>
      φ.app d (k, (SSet.const x : P ⟶ _).app d k)) familiesMap_comp).symm
    refine congrArg (fun w => g.app d (k, w)) ?_
    refine Eq.trans ?_ (Eq.trans (congrArg (fun φ : Δ[0] ⟶ Z => φ.app d
      (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) hf₀) ?_)
    · exact congrArg (f'.app d) (stdSimplex.ext _ _ fun _ => rfl)
    · exact (NatTrans.naturality_apply (coCartesianSectionsProj q g) _ x).symm)
  have hcomp : ∀ z : P _⦋0⦌,
      IsCoCartesianEdge q (G.app _ (P.σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1]))) := fun z => by
    rw [← component_eq_app_σ]
    exact hGe z
  have hzero : ∀ (d : SimplexCategoryᵒᵖ) (k : P.obj d),
      G.app d ((ι₀ : P ⟶ P ⊗ Δ[1]).app d k) =
        (familiesMap q g).app d (k, (SSet.const x : P ⟶ _).app d k) := fun d k =>
    congrArg (fun φ : P ⟶ X => φ.app d k) hG₀
  have hσx : ∀ k : P _⦋1⦌, (SSet.const x : P ⟶ _).app _ k =
      (coCartesianSections q g : SSet.{u}).σ 0 x := fun k => const_app_one x k
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies G f' hGq fun c y => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have h0 : IsCoCartesianEdge q (G.app _ ((ι₀ : P ⟶ P ⊗ Δ[1]).app _ c)) := by
      rw [hzero, hσx]
      exact isCoCartesianEdge_familiesMap c x
    fin_cases i
    · refine (congrArg (fun w => IsCoCartesianEdge q (G.app _ (c, w))) ?_).mpr h0
      exact stdSimplex.ext _ _ fun _ => rfl
    · have hdiag : IsCoCartesianEdge q (G.app _ (c, SSet.yonedaEquiv (𝟙 Δ[1]))) := by
        rw [← δ_one_cylinderUpper, δ_naturality_apply]
        refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
        · rw [← δ_naturality_apply, δ_two_cylinderUpper]
          exact h0
        · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
          exact hcomp _
      have h1 : IsCoCartesianEdge q (G.app _ ((ι₁ : P ⟶ P ⊗ Δ[1]).app _ c)) := by
        rw [← δ_zero_cylinderLower, δ_naturality_apply]
        refine IsCoCartesianEdge.second_of_triangle hq.1 _ ?_ ?_
        · rw [← δ_naturality_apply, δ_two_cylinderLower]
          exact hcomp _
        · rw [← δ_naturality_apply, δ_one_cylinderLower]
          exact hdiag
      refine (congrArg (fun w => IsCoCartesianEdge q (G.app _ (c, w))) ?_).mpr h1
      exact stdSimplex.ext _ _ fun _ => rfl
  have hG : ∀ (d : SimplexCategoryᵒᵖ) (k : P.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      (familiesMap q g).app d (k, h.app d t) = G.app d (k, t) := fun d k t => by
    have h' : P ◁ h ≫ familiesMap q g = G := (uncurry_eq_familiesMap h).symm.trans h₁
    exact congrArg (fun φ : P ⊗ Δ[1] ⟶ X => φ.app d (k, t)) h'
  refine ⟨SSet.yonedaEquiv h, ?_, ?_, fun k => ?_⟩
  · have hv : v₀ ≫ h = SSet.yonedaEquiv.symm x := by
      refine coCartesianFamilies_hom_ext ?_ ?_
      · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap]
        ext d ⟨k, t⟩
        refine (hG d k _).trans ?_
        refine Eq.trans ?_ ((hzero d k).trans ?_)
        · exact congrArg (fun w => G.app d (k, w))
            (stdSimplex.ext _ _ fun _ => congrArg (Fin.succAbove (1 : Fin 2)) (Fin.eq_zero _))
        · exact congrArg (fun w => (familiesMap q g).app d (k, w))
            (congrArg (fun r => (coCartesianSections q g : SSet.{u}).map r x)
              (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      · rw [Category.assoc, h₂, hf₀]
        exact SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    have := congrArg SSet.yonedaEquiv hv
    rwa [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at this
  · rw [← SSet.yonedaEquiv_comp, h₂]
    exact Equiv.apply_symm_apply _ _
  · change IsCoCartesianEdge q
      ((familiesMap q g).app _ (P.σ 0 k, h.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))))
    rw [hG]
    exact hcomp k

/-- The coCartesian families form a coCartesian fibration over their parameters. -/
theorem IsCoCartesianFibration.isCoCartesianFibration_familiesProj
    (hq : IsCoCartesianFibration q) : IsCoCartesianFibration (coCartesianSectionsProj q g) :=
  ⟨innerFibration_familiesProj hq.1, fun x f hf =>
    let ⟨e, he₁, he₂, he₃⟩ := hq.exists_familiesProj_lift x f hf
    ⟨e, he₁, he₂, hq.isCoCartesianEdge_familiesProj e he₃⟩⟩

/-- An edge of coCartesian families over a quasicategory of parameters is coCartesian exactly
when it is a family of coCartesian edges. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_familiesProj_iff [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (e : (coCartesianSections q g : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (coCartesianSectionsProj q g) e ↔
      ∀ k : P _⦋0⦌, IsCoCartesianEdge q ((familiesMap q g).app _ (P.σ 0 k, e)) := by
  refine ⟨fun he k => ?_, hq.isCoCartesianEdge_familiesProj e⟩
  have := hq.1
  have := innerFibration_familiesProj (g := g) hq.1
  obtain ⟨h, hh₁, hh₂, hh₃⟩ := hq.exists_familiesProj_lift _ ((coCartesianSectionsProj q g).app _ e)
    (δ_naturality_apply (coCartesianSectionsProj q g) 1 e).symm
  have hhc := hq.isCoCartesianEdge_familiesProj h hh₃
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hhc.exists_two_simplex e hh₁.symm
    (Z.σ 1 ((coCartesianSectionsProj q g).app _ e))
    ((δ_comp_σ_succ_apply (i := 1) _).trans hh₂.symm) (δ_comp_σ_self_apply (i := 1) _)
  have hr : IsCoCartesianEdge (coCartesianSectionsProj q g) ((coCartesianSections q g : SSet.{u}).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle inferInstance σ (hσ₂ ▸ hhc) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate
    (s := Z.δ 0 ((coCartesianSectionsProj q g).app _ e))
    ((δ_naturality_apply (coCartesianSectionsProj q g) 0 σ).trans ((congrArg (Z.δ 0) hσ).trans
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)))
  let c : (coCartesianSections q g : SSet.{u}) ⟶ X :=
    lift (SSet.const k) (𝟙 _) ≫ familiesMap q g
  have hc : ∀ w, c.app _ w = (familiesMap q g).app _ (P.σ 0 k, w) := fun w =>
    congrArg (fun z => (familiesMap q g).app _ (z, w)) (const_app_one k w)
  rw [← hc, ← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂, hc]
    exact hh₃ k
  · rw [← δ_naturality_apply]
    intro n σ₀ τ w hd
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(I.map c).ofEq hd.symm⟩

end InfinityCat
