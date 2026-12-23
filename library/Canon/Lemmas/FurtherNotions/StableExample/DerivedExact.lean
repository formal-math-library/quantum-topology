import Canon.InfinityCat.RightExact
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence
import Canon.Lemmas.FurtherNotions.StableExample.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Functors of derived infinity-categories are exact

The last corner of the universal square on a span of complexes is a sum of shifts of the corners of
the span, so an additive functor keeps its universal property.  Hence the functor of derived
infinity-categories of a functor with an exact left adjoint is exact.  For the restriction of
scalars along a flat map of rings it is t-exact too.

See more: Lurie, *Higher algebra*, Section 1.3.5.

## Main results

* `FurtherNotions.StableExample.isRightExact_derivedFunctor`: exactness.
* `FurtherNotions.StableExample.exists_isTExact_restrictScalars`: restriction of scalars.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits ZeroObject Simplicial Opposite SSet InfinityCat
  MonoidalCategory

noncomputable section

namespace FurtherNotions.StableExample

open EnrichedDGCategory CochainComplex.HomComplex FurtherTheory.DerivedInfinityCategory DGNerve
  CochainComplex

section Apex

variable {A B : Type u} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B] (Φ : A ⥤ B)
  [Φ.Additive]

variable {a b c d : CochainComplex A ℤ}

/-- **An additive functor keeps the universal property of the apex of a span.** -/
theorem map_spanApex_universal (φ : a ⟶ b) (γ : a ⟶ c) {V : CochainComplex B ℤ} {n m : ℤ}
    (hm : -1 + n = m) :
    (∀ ψ : Cochain ((Φ.mapHomologicalComplex _).obj (mappingCone (spanApex.edgesMap φ γ))) V n,
      ((Cochain.ofHom (spanApex.diag φ γ)).map Φ).comp ψ (zero_add n) = 0 →
      ((Cochain.ofHom (spanApex.right φ γ)).map Φ).comp ψ (zero_add n) = 0 →
      ((Cochain.ofHom (spanApex.bottom φ γ)).map Φ).comp ψ (zero_add n) = 0 →
      ((spanApex.upperCell φ γ).map Φ).comp ψ hm = 0 →
      ((spanApex.lowerCell φ γ).map Φ).comp ψ hm = 0 → ψ = 0) ∧
    ∀ (φ₀ : Cochain ((Φ.mapHomologicalComplex _).obj a) V n)
      (φ₁ : Cochain ((Φ.mapHomologicalComplex _).obj b) V n)
      (φ₂ : Cochain ((Φ.mapHomologicalComplex _).obj c) V n)
      (η₁ η₂ : Cochain ((Φ.mapHomologicalComplex _).obj a) V m),
      ∃ ψ : Cochain ((Φ.mapHomologicalComplex _).obj (mappingCone (spanApex.edgesMap φ γ))) V n,
        ((Cochain.ofHom (spanApex.diag φ γ)).map Φ).comp ψ (zero_add n) = φ₀ ∧
        ((Cochain.ofHom (spanApex.right φ γ)).map Φ).comp ψ (zero_add n) = φ₁ ∧
        ((Cochain.ofHom (spanApex.bottom φ γ)).map Φ).comp ψ (zero_add n) = φ₂ ∧
        ((spanApex.upperCell φ γ).map Φ).comp ψ hm = η₁ ∧
        ((spanApex.lowerCell φ γ).map Φ).comp ψ hm = η₂ := by
  have h₀ : (-1 : ℤ) + 1 = 0 := by lia
  have h₁ : (0 : ℤ) + 1 = 1 := by lia
  have hm' : 1 + m = n := by lia
  -- the five projections
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ :=
    spanApex.desc_leg (φ := φ) (γ := γ) h₀ (Cochain.ofHom (𝟙 a)) 0 0 0 0
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ :=
    spanApex.desc_leg (φ := φ) (γ := γ) h₀ 0 (Cochain.ofHom (𝟙 b)) 0 0 0
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ :=
    spanApex.desc_leg (φ := φ) (γ := γ) h₀ 0 0 (Cochain.ofHom (𝟙 c)) 0 0
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ :=
    spanApex.desc_leg (φ := φ) (γ := γ) h₁ 0 0 0 (Cochain.ofHom (𝟙 a)) 0
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ :=
    spanApex.desc_leg (φ := φ) (γ := γ) h₁ 0 0 0 0 (Cochain.ofHom (𝟙 a))
  generalize spanApex.desc h₀ (Cochain.ofHom (𝟙 a)) 0 0 0 0 = p₀ at a₀ a₁ a₂ a₃ a₄
  generalize spanApex.desc h₀ 0 (Cochain.ofHom (𝟙 b)) 0 0 0 = p₁ at b₀ b₁ b₂ b₃ b₄
  generalize spanApex.desc h₀ 0 0 (Cochain.ofHom (𝟙 c)) 0 0 = p₂ at c₀ c₁ c₂ c₃ c₄
  generalize spanApex.desc h₁ 0 0 0 (Cochain.ofHom (𝟙 a)) 0 = q₁ at d₀ d₁ d₂ d₃ d₄
  generalize spanApex.desc h₁ 0 0 0 0 (Cochain.ofHom (𝟙 a)) = q₂ at e₀ e₁ e₂ e₃ e₄
  have hid : Cochain.ofHom (𝟙 (mappingCone (spanApex.edgesMap φ γ))) =
      p₀.comp (Cochain.ofHom (spanApex.diag φ γ)) (zero_add 0) +
      p₁.comp (Cochain.ofHom (spanApex.right φ γ)) (zero_add 0) +
      p₂.comp (Cochain.ofHom (spanApex.bottom φ γ)) (zero_add 0) +
      q₁.comp (spanApex.upperCell φ γ) (add_neg_cancel 1) +
      q₂.comp (spanApex.lowerCell φ γ) (add_neg_cancel 1) := by
    have k : ∀ (x x' : Cochain a (mappingCone (spanApex.edgesMap φ γ)) (-1))
        (y : Cochain (mappingCone (spanApex.edgesMap φ γ)) a 1), x.comp (y.comp x'
          (add_neg_cancel 1)) (add_zero (-1)) = (x.comp y (neg_add_cancel 1)).comp x'
          (zero_add (-1)) := fun x x' y => (Cochain.comp_assoc _ _ _ _ _ (by lia)).symm
    refine spanApex.ext h₀ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Cochain.comp_add, Cochain.comp_id, ← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc_of_third_is_zero_cochain, k, a₀, a₁, a₂, a₃, a₄, b₀, b₁, b₂, b₃, b₄,
      c₀, c₁, c₂, c₃, c₄, d₀, d₁, d₂, d₃, d₄, e₀, e₁, e₂, e₃, e₄, Cochain.id_comp,
      Cochain.zero_comp, add_zero, zero_add]
  have k₀ : ∀ K : CochainComplex A ℤ, (Cochain.ofHom (𝟙 K)).map Φ = Cochain.ofHom (𝟙 _) :=
    fun K => by rw [Cochain.map_ofHom, CategoryTheory.Functor.map_id]
  have k₁ : ∀ {W K L : CochainComplex B ℤ} (y : Cochain W K 1) (x : Cochain K L (-1))
      (ψ : Cochain L V n), (y.comp x (add_neg_cancel 1)).comp ψ (zero_add n) =
        y.comp (x.comp ψ hm) hm' := fun y x ψ => Cochain.comp_assoc _ _ _ _ _ (by lia)
  have k₂ : ∀ {W K L : CochainComplex B ℤ} (x : Cochain W K (-1)) (y : Cochain K L 1)
      (η : Cochain L V m), x.comp (y.comp η hm') hm = (x.comp y (neg_add_cancel 1)).comp η
        (zero_add m) := fun x y η => (Cochain.comp_assoc _ _ _ _ _ (by lia)).symm
  refine ⟨fun ψ h₀ h₁ h₂ h₃ h₄ => ?_, fun φ₀ φ₁ φ₂ η₁ η₂ => ⟨(p₀.map Φ).comp φ₀ (zero_add n) +
    (p₁.map Φ).comp φ₁ (zero_add n) + (p₂.map Φ).comp φ₂ (zero_add n) + (q₁.map Φ).comp η₁ hm' +
    (q₂.map Φ).comp η₂ hm', ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := congrArg (fun z => (z.map Φ).comp ψ (zero_add n)) hid
    simp only [Cochain.map_add, Cochain.map_comp, Cochain.add_comp, k₁,
      Cochain.comp_assoc_of_second_is_zero_cochain, h₀, h₁, h₂, h₃, h₄, Cochain.comp_zero,
      add_zero] at h
    rwa [k₀, Cochain.id_comp] at h
  all_goals
    simp only [Cochain.comp_add, ← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc_of_second_is_zero_cochain, k₂, ← Cochain.map_comp, a₀, a₁, a₂, a₃, a₄,
      b₀, b₁, b₂, b₃, b₄, c₀, c₁, c₂, c₃, c₄, d₀, d₁, d₂, d₃, d₄, e₀, e₁, e₂, e₃, e₄, k₀,
      Cochain.map_zero, Cochain.zero_comp, add_zero, zero_add, Cochain.id_comp]

end Apex

section Data

variable {k : Type w} [CommRing k] {C D : Type u} [EnrichedDGCategory.{v} k C]
  [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D) {x y z t : C}

/-- The values of the image of a square. -/
def mapData (X : SquareData k x y z t) :
    SquareData k (F.obj x) (F.obj y) (F.obj z) (F.obj t) :=
  have hd : ∀ {X Y : C} (p q : ℤ) (f : (hom (k := k) X Y).X p),
      ((hom (k := k) (F.obj X) (F.obj Y)).d p q).hom (((F.map X Y).f p).hom f) =
        ((F.map X Y).f q).hom (((hom (k := k) X Y).d p q).hom f) :=
    fun p q f => congrArg (fun φ => φ.hom f) ((F.map _ _).comm p q)
  { top := ((F.map x y).f 0).hom X.top
    left := ((F.map x z).f 0).hom X.left
    right := ((F.map y t).f 0).hom X.right
    bottom := ((F.map z t).f 0).hom X.bottom
    diag := ((F.map x t).f 0).hom X.diag
    upperCell := ((F.map x t).f 1).hom X.upperCell
    lowerCell := ((F.map x t).f 1).hom X.lowerCell
    d_top := by rw [hd, X.d_top, map_zero]
    d_left := by rw [hd, X.d_left, map_zero]
    d_right := by rw [hd, X.d_right, map_zero]
    d_bottom := by rw [hd, X.d_bottom, map_zero]
    d_diag := by rw [hd, X.d_diag, map_zero]
    d_upperCell := by rw [hd, X.d_upperCell, map_sub, F.map_comp]
    d_lowerCell := by rw [hd, X.d_lowerCell, map_sub, F.map_comp] }

/-- The image of a triangle is the triangle of the images. -/
theorem image_triangle {φ : (hom (k := k) x y).X 0} {ψ : (hom (k := k) y z).X 0}
    {χ : (hom (k := k) x z).X 0} {H : (hom (k := k) x z).X 1}
    (hφ : ((hom (k := k) x y).d 0 (-1)).hom φ = 0) (hψ : ((hom (k := k) y z).d 0 (-1)).hom ψ = 0)
    (hχ : ((hom (k := k) x z).d 0 (-1)).hom χ = 0)
    (hH : ((hom (k := k) x z).d 1 0).hom H = comp (k := k) 0 0 0 (add_zero 0) ψ φ - χ)
    (hφ' hψ' hχ' hH') :
    (triangle φ ψ χ H hφ hψ hχ hH).image F =
      triangle (((F.map x y).f 0).hom φ) (((F.map y z).f 0).hom ψ) (((F.map x z).f 0).hom χ)
        (((F.map x z).f 1).hom H) hφ' hψ' hχ' hH' := by
  have h01 : DGNerve.IsChain (n := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h12 : DGNerve.IsChain (n := 2) 1 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h02 : DGNerve.IsChain (n := 2) 0 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h012 : DGNerve.IsChain (n := 2) 0 2 (fun _ : Fin 1 => (1 : Fin 3)) :=
    ⟨by decide, fun _ _ _ => le_rfl, fun _ => by decide, fun _ => by decide⟩
  refine triangle_ext (funext fun i => by fin_cases i <;> rfl) ?_ ?_ ?_ ?_
  · exact (heq_of_eq (Simplex.rawValue_eq _ h01)).trans (heq_of_eq (Simplex.rawValue_eq _ h01).symm)
  · exact (heq_of_eq (Simplex.rawValue_eq _ h12)).trans (heq_of_eq (Simplex.rawValue_eq _ h12).symm)
  · exact (heq_of_eq (Simplex.rawValue_eq _ h02)).trans (heq_of_eq (Simplex.rawValue_eq _ h02).symm)
  · exact (heq_of_eq (Simplex.rawValue_eq _ h012)).trans
      (heq_of_eq (Simplex.rawValue_eq _ h012).symm)

end Data

section Exact

variable {A B : Type u} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B] {L : B ⥤ A}
  {Φ : A ⥤ B} [L.Additive] [Φ.Additive] [L.PreservesHomology] [L.PreservesMonomorphisms]
  {a b c d : ChainComplex A ℤ}

/-- Composites with the images of legs continued by an isomorphism. -/
theorem map_comp_inv {K W X : CochainComplex A ℤ} {V : CochainComplex B ℤ} (i : W ≅ K) {p n m : ℤ}
    (f : Cochain X K p) (ψ : Cochain ((Φ.mapHomologicalComplex _).obj W) V n) (h : p + n = m) :
    (f.map Φ).comp ((Cochain.ofHom ((Φ.mapHomologicalComplex _).map i.inv)).comp ψ (zero_add n)) h =
      ((f.comp (Cochain.ofHom i.inv) (add_zero p)).map Φ).comp ψ h := by
  rw [Cochain.map_comp, Cochain.map_ofHom, Cochain.comp_assoc_of_second_is_zero_cochain]

/-- **The image of the universal data on a span is universal.** -/
theorem isUniversal_mapData (φ : reindexUp A a ⟶ reindexUp A b) (γ : reindexUp A a ⟶ reindexUp A c)
    (P : Set (ChainComplex B ℤ)) :
    (mapData (complexFunctor Φ) (spanData φ γ)).IsUniversal P where
  eq_zero {V} _ r ψ h₀ h₁ h₂ h₃ h₄ := by
    let i := upIso (mappingCone (spanApex.edgesMap φ γ))
    let x : Cochain ((Φ.mapHomologicalComplex _).obj (reindexUp A (spanCorner φ γ)))
      (reindexUp B V) (-r) := ψ
    have h := (map_spanApex_universal Φ φ γ (V := reindexUp B V)
      (show -1 + -r = -(r + 1) by lia)).1 _
      ((map_comp_inv i _ x _).trans ?_) ((map_comp_inv i _ x _).trans ?_)
      ((map_comp_inv i _ x _).trans ?_) ((map_comp_inv i _ x _).trans ?_)
      ((map_comp_inv i _ x _).trans ?_)
    · have h' := congrArg (fun y => (Cochain.ofHom ((Φ.mapHomologicalComplex _).map i.hom)).comp y
        (zero_add _)) h
      rwa [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Cochain.id_comp, Cochain.comp_zero] at h'
    · rw [← Cochain.ofHom_comp]
      exact h₀
    · rw [← Cochain.ofHom_comp]
      exact h₁
    · rw [← Cochain.ofHom_comp]
      exact h₂
    · exact h₃
    · exact h₄
  exists_comp_eq {V} _ r φ₀ φ₁ φ₂ η₁ η₂ := by
    let i := upIso (mappingCone (spanApex.edgesMap φ γ))
    obtain ⟨x, e₀, e₁, e₂, e₃, e₄⟩ := (map_spanApex_universal Φ φ γ (V := reindexUp B V)
      (show -1 + -(r : ℤ) = -((r + 1 : ℕ) : ℤ) by lia)).2 φ₀ φ₁ φ₂ η₁ η₂
    let y : Cochain ((Φ.mapHomologicalComplex _).obj (reindexUp A (spanCorner φ γ)))
      (reindexUp B V) (-(r : ℤ)) :=
        (Cochain.ofHom ((Φ.mapHomologicalComplex _).map i.hom)).comp x (zero_add _)
    have hy : (Cochain.ofHom ((Φ.mapHomologicalComplex _).map i.inv)).comp y (zero_add _) = x := by
      rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
        ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Cochain.id_comp]
    have k {X : CochainComplex A ℤ} {p m : ℤ} (f : Cochain X _ p) (h : p + -(r : ℤ) = m) :
        ((f.comp (Cochain.ofHom i.inv) (add_zero p)).map Φ).comp y h = (f.map Φ).comp x h :=
      (map_comp_inv i f y h).symm.trans (congrArg (fun y => Cochain.comp _ y h) hy)
    refine ⟨y, Eq.trans ?_ e₀, Eq.trans ?_ e₁, Eq.trans ?_ e₂, Eq.trans ?_ e₃, Eq.trans ?_ e₄⟩
    · exact (congrArg (fun f => (Cochain.map f Φ).comp y _) (Cochain.ofHom_comp _ _)).trans (k _ _)
    · exact (congrArg (fun f => (Cochain.map f Φ).comp y _) (Cochain.ofHom_comp _ _)).trans (k _ _)
    · exact (congrArg (fun f => (Cochain.map f Φ).comp y _) (Cochain.ofHom_comp _ _)).trans (k _ _)
    · exact k _ _
    · exact k _ _

/-- The image of a square has the images of its values. -/
theorem isValuesOf_comp (adj : L ⊣ Φ) {X : SquareData ℤ a b c d}
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A}
    (h : X.IsValuesOf (P := {M | IsFibrantComplex A M}) z) :
    (mapData (complexFunctor Φ) X).IsValuesOf (P := {M | IsFibrantComplex B M})
      (z ≫ derivedFunctor adj) where
  upper_eq := (congrArg (fun t => DGNerve.Simplex.image (complexFunctor Φ) t) h.upper_eq).trans
    (image_triangle _ _ _ _ _ _ _ _ _)
  lower_eq := (congrArg (fun t => DGNerve.Simplex.image (complexFunctor Φ) t) h.lower_eq).trans
    (image_triangle _ _ _ _ _ _ _ _ _)

/-- **A square with universal data is a pushout square.** -/
theorem isPushoutSquare_of_isUniversal {X : SquareData ℤ a b c d}
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A}
    (h : X.IsValuesOf (P := {M | IsFibrantComplex A M}) z)
    (hX : X.IsUniversal {M | IsFibrantComplex A M}) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have ha : IsFibrantComplex A a := h.obj₀₀ ▸ obj_mem z 0 0
  have hb : IsFibrantComplex A b := h.obj₁₀ ▸ obj_mem z 1 0
  have hc : IsFibrantComplex A c := h.obj₀₁ ▸ obj_mem z 0 1
  have hd : IsFibrantComplex A d := h.obj₁₁ ▸ obj_mem z 1 1
  obtain ⟨ψ, e, h₀, h₁, hψ, p₀, p₁, p₂, p₃, p₄, hpo⟩ := SquareData.exists_tail
    (P := {M | IsFibrantComplex A M}) ha hb hc hd hX h rfl rfl
  refine hpo ?_
  obtain ⟨q, hq, hqiso⟩ := exists_edgeMap e h₀ h₁
  have hid : ψ = EnrichedDGCategory.id (k := ℤ) d := by
    have key {p n : ℤ} (h : 0 + p = n) {v : ChainComplex A ℤ} (l : (hom (k := ℤ) v d).X p)
        (l' : (hom (k := ℤ) v d).X n) (hl : comp (k := ℤ) 0 p n h ψ l = l')
        (hl' : comp (k := ℤ) 0 p n h (EnrichedDGCategory.id (k := ℤ) d) l = l') :
        comp (k := ℤ) 0 p n h (ψ - EnrichedDGCategory.id (k := ℤ) d) l = 0 := by
      rw [map_sub, LinearMap.sub_apply, hl, hl', sub_self]
    have e {p : ℤ} {v : ChainComplex A ℤ} (l : (hom (k := ℤ) v d).X p) :=
      EnrichedDGCategory.id_comp p l
    exact sub_eq_zero.1 (hX.eq_zero hd 0 _ (key _ _ _ p₀ (e _)) (key _ _ _ p₁ (e _))
      (key _ _ _ p₂ (e _)) (key _ _ _ p₃ (e _)) (key _ _ _ p₄ (e _)))
  obtain rfl : q = 𝟙 _ := Cochain.ofHom_injective (hq.symm.trans (hψ.trans hid))
  rw [hqiso, CategoryTheory.Functor.map_id]
  infer_instance

/-- **The functor of derived infinity-categories is exact.** -/
theorem isRightExact_derivedFunctor (adj : L ⊣ Φ) :
    InfinityCat.IsRightExact (derivedFunctor adj) := by
  have hA := isStableCategory_derivedInfinityCategory A
  let o : (derivedInfinityCategory A) _⦋0⦌ :=
    ⟨(nerveToDGNerve ℤ _).app (op ⦋0⦌) (ComposableArrows.mk₀ (ZeroCycles.mk (ofUp 0))),
      (vertex_mem_fullSubcomplex_iff_pred _ _).2 isFibrantComplex_ofUp_zero⟩
  have ho : IsZeroVertex (derivedInfinityCategory A) o := isZeroVertex_of_obj_eq rfl
  have ho' : IsZeroVertex (derivedInfinityCategory B) ((derivedFunctor adj).app _ o) :=
    isZeroVertex_of_isZero (Functor.map_isZero (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
      ((isZero_zero (CochainComplex A ℤ)).of_iso (upIso 0)))
  have key := (isRightExact_iff_isColimitCocone _).1 (isRightExact_of_map_pushoutSquares
    (derivedFunctor adj) (isStronglyInitial_of_isHomInitial ho.1)
    (isStronglyInitial_of_isHomInitial ho'.1)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hA) _) fun w hw => ?_)
  · exact fun K _ h x hh => key K h x hh
  obtain ⟨X, hX⟩ := SquareData.exists_squareData (P := {M | IsFibrantComplex A M}) w
  obtain ⟨φ, hφ⟩ := exists_eq_ofHom X.top X.d_top
  obtain ⟨γ, hγ⟩ := exists_eq_ofHom X.left X.d_left
  have ha := obj_mem w 0 0
  have hb := obj_mem w 1 0
  have hc := obj_mem w 0 1
  obtain ⟨z, hz⟩ := (spanData φ γ).exists_square (P := {M | IsFibrantComplex A M}) ha hb hc
    (isFibrantComplex_spanCorner φ γ ha hb hc)
  have h := areNaturallyEquivalent_of_isPushoutSquare hw
    (isPushoutSquare_of_isUniversal hz (isUniversal_spanData φ γ))
    (Eq.subst (motive := AreNaturallyEquivalent (spanOf w)) (SquareData.span_eq hX hz hφ hγ)
      (areNaturallyEquivalent_refl _))
  exact (h.comp_right (derivedFunctor adj)).isPushoutSquare
    (isPushoutSquare_of_isUniversal (isValuesOf_comp adj hz) (isUniversal_mapData φ γ _))

end Exact

/-- **Restriction of scalars along a flat map of rings** is an exact and t-exact functor of derived
infinity-categories. -/
theorem exists_isTExact_restrictScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) :
    ∃ F : derivedInfinityCategory (ModuleCat.{u} S) ⟶ derivedInfinityCategory (ModuleCat.{u} R),
      (∀ x, derivedUnderlying _ (F.app _ x) =
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (derivedUnderlying _ x)) ∧
      InfinityCat.IsRightExact F ∧
      IsTExact F (derivedGE (ModuleCat.{u} S) 0) (derivedLE (ModuleCat.{u} S) 0)
        (derivedGE (ModuleCat.{u} R) 0) (derivedLE (ModuleCat.{u} R) 0) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  exact ⟨derivedFunctor (ModuleCat.extendRestrictScalarsAdj f), fun _ => rfl,
    isRightExact_derivedFunctor _, isTExact_derivedFunctor _ 0 0⟩

end FurtherNotions.StableExample
