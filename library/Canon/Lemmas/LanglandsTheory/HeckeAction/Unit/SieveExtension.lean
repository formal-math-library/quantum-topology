import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Changing a left fibration over vertices closed under sources of edges

Let `q : P ⟶ S` be a map and `Z` a set of vertices of `S` that contains the source of every edge
into it, so that its vertices come first in every simplex.  Given `qV : V ⟶ S` over the full
simplicial subset on `Z` and `f : V ⟶ P` over `S`, the simplices of `P` with a lift to `V` of
their part over `Z` form a simplicial set over `S`, equal to `V` over `Z` and to `P` away from
it.  It is a left fibration when `q` and `V` are.

## Main definitions and results

* `LanglandsTheory.sieveExtension`: the simplicial set, with `sieveExtension.toBase`.
* `LanglandsTheory.sieveExtension.lift`: maps into it.
* `LanglandsTheory.leftFibrations_sieveExtension`: it is a left fibration.
-/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsTheory

variable {S P V T : SSet.{w}} (q : P ⟶ S) (Z : Set (S _⦋0⦌)) (f : V ⟶ P)

/-- The part of a parameter over the set of vertices. -/
abbrev sievePart (a : T ⟶ P) : T.Subcomplex :=
  (fullSubcomplex S Z).preimage (a ≫ q)

/-- A simplex with a lift of its part over the set of vertices. -/
@[ext (iff := false)]
structure SieveSimplex (d : SimplexCategoryᵒᵖ) where
  /-- The simplex. -/
  point : (SSet.stdSimplex.obj d.unop) ⟶ P
  /-- The lift. -/
  part : (sievePart q Z point : SSet.{w}) ⟶ V
  /-- It lifts the part. -/
  part_comp : part ≫ f = (sievePart q Z point).ι ≫ point

variable {q Z f}

/-- Two simplices are equal when their points are and their lifts agree. -/
theorem SieveSimplex.ext_of {d : SimplexCategoryᵒᵖ} {x y : SieveSimplex q Z f d}
    (h : x.point = y.point)
    (h' : ∀ e t (ht : t ∈ (sievePart q Z x.point).obj e) (ht' : t ∈ (sievePart q Z y.point).obj e),
      x.part.app e ⟨t, ht⟩ = y.part.app e ⟨t, ht'⟩) : x = y := by
  obtain ⟨a, r, hr⟩ := x
  obtain ⟨a', r', hr'⟩ := y
  obtain rfl : a = a' := h
  refine SieveSimplex.ext rfl (heq_of_eq ?_)
  exact SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun t => h' e t.1 t.2 t.2

variable (q Z f)

/-- The restriction of parts along a map of simplices. -/
def sievePartMap {A B : SSet.{w}} (g : A ⟶ B) (a : B ⟶ P) :
    (sievePart q Z (g ≫ a) : SSet.{w}) ⟶ (sievePart q Z a : SSet.{w}) :=
  Subcomplex.lift ((sievePart q Z (g ≫ a)).ι ≫ g) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)

/-- **The extension of `V` by `P`**: simplices of `P` with lifts of their parts over the set. -/
def sieveExtension : SSet.{w} where
  obj d := SieveSimplex q Z f d
  map {d d'} θ := ↾fun x =>
    ⟨SSet.stdSimplex.map θ.unop ≫ x.point,
      sievePartMap q Z (SSet.stdSimplex.map θ.unop) x.point ≫ x.part,
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) x.part_comp).trans
        ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)))⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => SieveSimplex.ext_of ?_ fun e t ht ht' => ?_
    · exact (congrArg (· ≫ x.point) (SSet.stdSimplex.map_id _)).trans (Category.id_comp _)
    · refine congrArg (x.part.app e) (Subtype.ext ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id d.unop) e) t
  map_comp {d₁ d₂ d₃} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => SieveSimplex.ext_of ?_ fun e t ht ht' => ?_
    · exact (congrArg (· ≫ x.point) (SSet.stdSimplex.map_comp θ'.unop θ.unop)).trans
        (Category.assoc _ _ _)
    · refine congrArg (x.part.app e) (Subtype.ext ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (SSet.stdSimplex.map_comp θ'.unop θ.unop) e) t

/-- Its map to the underlying simplices. -/
def sieveExtension.toBase : sieveExtension q Z f ⟶ P where
  app d := ↾fun x : SieveSimplex q Z f d => SSet.yonedaEquiv x.point
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : SieveSimplex q Z f d) => ?_
    obtain ⟨t, ht⟩ : ∃ t, SSet.yonedaEquiv.symm t = x.point := ⟨_, Equiv.symm_apply_apply _ _⟩
    change SSet.yonedaEquiv (SSet.stdSimplex.map θ.unop ≫ x.point) =
      P.map θ (SSet.yonedaEquiv x.point)
    rw [← ht, SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rfl

variable {q Z f}

/-- The map of simplices of a map and a lift of its part. -/
def sieveExtension.lift (a : T ⟶ P) (r : (sievePart q Z a : SSet.{w}) ⟶ V)
    (hr : r ≫ f = (sievePart q Z a).ι ≫ a) : T ⟶ sieveExtension q Z f where
  app d := ↾fun x => (⟨SSet.yonedaEquiv.symm x ≫ a,
    sievePartMap q Z (SSet.yonedaEquiv.symm x) a ≫ r,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans
      ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)))⟩ : SieveSimplex q Z f d)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => SieveSimplex.ext_of ?_ fun e t ht ht' => ?_
    · exact (congrArg (· ≫ a) (SSet.yonedaEquiv_symm_naturality_left θ.unop x)).symm.trans
        (Category.assoc _ _ _)
    · refine congrArg (r.app e) (Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (SSet.yonedaEquiv_symm_naturality_left θ.unop x) e) t).symm

/-- The part of a map into the extension. -/
def sieveExtension.part (k : T ⟶ sieveExtension q Z f) :
    (sievePart q Z (k ≫ sieveExtension.toBase q Z f) : SSet.{w}) ⟶ V where
  app d := ↾fun t => (k.app d t.1 : SieveSimplex q Z f d).part.app d
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), t.2⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    obtain ⟨t, ht⟩ := t
    have hk : k.app d' (T.map θ t) = (sieveExtension q Z f).map θ (k.app d t) :=
      k.naturality_apply θ t
    refine Eq.trans ?_ ((k.app d t : SieveSimplex q Z f d).part.naturality_apply θ _)
    change (k.app d' (T.map θ t) : SieveSimplex q Z f d').part.app d' _ = _
    suffices ∀ (x : SieveSimplex q Z f d') (hx : x = (sieveExtension q Z f).map θ (k.app d t))
        (h : SSet.stdSimplex.objEquiv.symm (𝟙 _) ∈ (sievePart q Z x.point).obj d'),
        x.part.app d' ⟨_, h⟩ = (k.app d t : SieveSimplex q Z f d).part.app d'
          ((sievePart q Z (k.app d t : SieveSimplex q Z f d).point : SSet.{w}).map θ ⟨_, ht⟩) from
      this _ hk _
    rintro _ rfl h
    rfl

theorem sieveExtension.part_comp (k : T ⟶ sieveExtension q Z f) :
    part k ≫ f = (sievePart q Z (k ≫ toBase q Z f)).ι ≫ k ≫ toBase q Z f := by
  ext d t
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (k.app d t.1 : SieveSimplex q Z f d).part_comp d) _

theorem sieveExtension.lift_toBase (a : T ⟶ P) (r : (sievePart q Z a : SSet.{w}) ⟶ V)
    (hr : r ≫ f = (sievePart q Z a).ι ≫ a) : lift a r hr ≫ toBase q Z f = a := by
  ext d x
  exact congrArg (a.app d) (Equiv.apply_symm_apply SSet.yonedaEquiv x)

/-- Lifts of the same map are equal when their parts agree. -/
theorem sieveExtension.lift_congr {a a' : T ⟶ P} {r : (sievePart q Z a : SSet.{w}) ⟶ V}
    {r' : (sievePart q Z a' : SSet.{w}) ⟶ V} (hr : r ≫ f = (sievePart q Z a).ι ≫ a)
    (hr' : r' ≫ f = (sievePart q Z a').ι ≫ a') (h : a = a')
    (h' : ∀ e t (ht : t ∈ (sievePart q Z a).obj e) (ht' : t ∈ (sievePart q Z a').obj e),
      r.app e ⟨t, ht⟩ = r'.app e ⟨t, ht'⟩) : lift a r hr = lift a' r' hr' := by
  subst h
  obtain rfl : r = r' := SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun t =>
    h' e t.1 t.2 t.2
  rfl

theorem sieveExtension.comp_lift {T' : SSet.{w}} (g : T' ⟶ T) (a : T ⟶ P)
    (r : (sievePart q Z a : SSet.{w}) ⟶ V) (hr : r ≫ f = (sievePart q Z a).ι ≫ a) :
    g ≫ lift a r hr = lift (g ≫ a) (sievePartMap q Z g a ≫ r)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans
        ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)))) := by
  ext d x
  refine SieveSimplex.ext_of ?_ fun e t ht ht' => congrArg (r.app e) (Subtype.ext ?_)
  · exact (congrArg (· ≫ a) (SSet.yonedaEquiv_symm_comp x g)).symm.trans (Category.assoc _ _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.yonedaEquiv_symm_comp x g) e) t).symm

/-- A map into the extension is the lift of its composite and its part. -/
theorem sieveExtension.lift_part (k : T ⟶ sieveExtension q Z f) :
    lift (k ≫ toBase q Z f) (part k) (part_comp k) = k := by
  ext d x
  refine SieveSimplex.ext_of ?_ fun e t ht ht' => ?_
  · refine SSet.yonedaEquiv.injective ?_
    exact congrArg ((k ≫ toBase q Z f).app d) (Equiv.apply_symm_apply SSet.yonedaEquiv x)
  · change (k.app e ((SSet.yonedaEquiv.symm x).app e t) : SieveSimplex q Z f e).part.app e _ = _
    suffices ∀ (y : SieveSimplex q Z f e) (hy : y = (sieveExtension q Z f).map
        (SSet.stdSimplex.objEquiv t).op (k.app d x))
        (h : SSet.stdSimplex.objEquiv.symm (𝟙 _) ∈ (sievePart q Z y.point).obj e),
        y.part.app e ⟨_, h⟩ = (k.app d x : SieveSimplex q Z f d).part.app e ⟨t, ht'⟩ from
      this _ (k.naturality_apply _ _) _
    rintro _ rfl h
    refine congrArg ((k.app d x : SieveSimplex q Z f d).part.app e) (Subtype.ext ?_)
    exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv t))

/-- **The extension is a left fibration**: when the vertices contain the source of every edge
into them, `q` is a left fibration and `V` lifts against left horns over the vertices. -/
theorem leftFibrations_sieveExtension (hq : leftFibrations q)
    (hZ : ∀ e : S _⦋1⦌, S.δ 0 e ∈ Z → S.δ 1 e ∈ Z)
    (hV : ∀ {n : ℕ} (i : Fin (n + 2)), i < Fin.last (n + 1) → ∀ (u : (Λ[n + 1, i] : SSet.{w}) ⟶ V)
      (σ : Δ[n + 1] ⟶ S), u ≫ f ≫ q = Λ[n + 1, i].ι ≫ σ →
      Subcomplex.range σ ≤ fullSubcomplex S Z →
      ∃ x : Δ[n + 1] ⟶ V, Λ[n + 1, i].ι ≫ x = u ∧ x ≫ f ≫ q = σ) :
    leftFibrations (sieveExtension.toBase q Z f ≫ q) := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {u σ} sq => ?_⟩
  set a := u ≫ sieveExtension.toBase q Z f with ha
  have haσ : a ≫ q = Λ[n + 1, i].ι ≫ σ := (Category.assoc _ _ _).trans sq.w
  have mem {e : SimplexCategoryᵒᵖ} {t : Δ[n + 1].obj e} (ht : t ∈ Λ[n + 1, i].obj e)
      (htσ : σ.app e t ∈ (fullSubcomplex S Z).obj e) :
      (⟨t, ht⟩ : (Λ[n + 1, i] : SSet.{w}).obj e) ∈ (sievePart q Z a).obj e := by
    change (a ≫ q).app e _ ∈ (fullSubcomplex S Z).obj e
    rw [haσ]
    exact htσ
  suffices ∃ (x : Δ[n + 1] ⟶ P) (r : (sievePart q Z x : SSet.{w}) ⟶ V),
      Λ[n + 1, i].ι ≫ x = a ∧ x ≫ q = σ ∧ ∃ hr : r ≫ f = (sievePart q Z x).ι ≫ x,
      ∀ e t (ht : t ∈ (sievePart q Z a).obj e) (ht' : t.1 ∈ (sievePart q Z x).obj e),
        r.app e ⟨t.1, ht'⟩ = (sieveExtension.part u).app e ⟨t, ht⟩ by
    obtain ⟨x, r, hxa, hxσ, hr, h⟩ := this
    refine ⟨⟨{ l := sieveExtension.lift x r hr, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [sieveExtension.comp_lift]
      refine Eq.trans ?_ (sieveExtension.lift_part u)
      exact sieveExtension.lift_congr _ _ hxa fun e t ht ht' => h e t ht' ht
    · rw [← Category.assoc, sieveExtension.lift_toBase, hxσ]
  by_cases hlast : σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) ∈ Z
  · have hσ : Subcomplex.range σ ≤ fullSubcomplex S Z := range_le_fullSubcomplex σ fun y => by
      obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
      have h := hZ (σ.app _ (SSet.stdSimplex.edge (n + 1) j (Fin.last (n + 1)) j.le_last))
      simp only [SimplicialObject.δ, ← NatTrans.naturality_apply] at h
      refine cast ?_ (h (cast ?_ hlast))
      · refine congrArg (σ.app _ · ∈ Z) (SSet.stdSimplex.obj₀Equiv.injective ?_)
        rfl
      · refine congrArg (σ.app _ · ∈ Z) (SSet.stdSimplex.obj₀Equiv.injective ?_)
        rfl
    let u' : (Λ[n + 1, i] : SSet.{w}) ⟶ V :=
      Subcomplex.lift (𝟙 _) (show _ ≤ sievePart q Z a by
        rintro e _ ⟨t, rfl⟩
        exact mem t.2 (hσ e ⟨t.1, rfl⟩)) ≫ sieveExtension.part u
    have hu' : u' ≫ f = a := by
      rw [Category.assoc, sieveExtension.part_comp, Subcomplex.lift_ι_assoc]
      exact Category.id_comp _
    obtain ⟨x, hx, hx'⟩ := hV i hi u' σ (by rw [← Category.assoc, hu', haσ]) hσ
    refine ⟨x ≫ f, (sievePart q Z (x ≫ f)).ι ≫ x, by rw [← Category.assoc, hx, hu'], 
      (Category.assoc _ _ _).trans hx', Category.assoc _ _ _, fun e t ht ht' => ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hx e) t
  · have sq' : CommSq a Λ[n + 1, i].ι q σ := ⟨haσ⟩
    have : HasLiftingProperty Λ[n + 1, i].ι q := hq _ (.intro i hi)
    have hle : sievePart q Z sq'.lift ≤ Λ[n + 1, i] := by
      intro e t ht
      replace ht : (sq'.lift ≫ q).app e t ∈ (fullSubcomplex S Z).obj e := ht
      rw [sq'.fac_right] at ht
      rw [mem_horn_iff]
      intro huniv
      have hmem : Fin.last (n + 1) ∈ Set.range (SSet.stdSimplex.asOrderHom t) ∪ {i} :=
        huniv ▸ Set.mem_univ _
      obtain ⟨k, hk⟩ := hmem.resolve_right fun h => hi.ne (Set.mem_singleton_iff.1 h).symm
      refine hlast ?_
      have h := ht (SimplexCategory.const ⦋0⦌ e.unop k)
      rw [← NatTrans.naturality_apply] at h
      refine cast (congrArg (σ.app _ · ∈ Z) ?_) h
      exact SSet.stdSimplex.obj₀Equiv.injective hk
    refine ⟨sq'.lift, Subcomplex.lift (Subcomplex.homOfLE hle) (show _ ≤ sievePart q Z a by
        rintro e _ ⟨t, rfl⟩
        have h : (sq'.lift ≫ q).app e t.1 ∈ (fullSubcomplex S Z).obj e := t.2
        rw [sq'.fac_right] at h
        exact mem (hle e t.2) h) ≫ sieveExtension.part u,
      sq'.fac_left, sq'.fac_right, ?_, fun e t ht ht' => rfl⟩
    rw [Category.assoc, sieveExtension.part_comp, Subcomplex.lift_ι_assoc]
    refine (congrArg (_ ≫ ·) sq'.fac_left.symm).trans ?_
    rw [← Category.assoc, Subcomplex.homOfLE_ι]

end LanglandsTheory
