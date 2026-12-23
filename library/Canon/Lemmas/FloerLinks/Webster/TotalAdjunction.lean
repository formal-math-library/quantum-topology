/-
The adjunction of the totalisations of two finite complexes of adjoint functors.
-/
import Canon.Lemmas.Algebra.Homology.FiniteTotal
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Totalised tensor products and totalised complexes of maps

Let `Ψ` take objects of `A` to complexes in `B` and `Φ` objects of `B` to complexes in `A`, both
in finitely many degrees, with `Ψ^p` left adjoint to `Φ^(-p)` and the differentials corresponding
up to the sign `(-1)^p`; the adjointness is given by the natural additive bijections of maps.  The totalisation of `Ψ` on complexes is then left adjoint to that of
`Φ`, with no bound on the complexes.  For a bounded complex of bimodules these are the tensor
product with it and the complex of maps out of it.

## Main definitions

* `FloerLinks.Webster.finTot`: the totalisation of a complex-valued functor.
* `FloerLinks.Webster.totalAdjunction`: the adjunction.

## Main results

* `FloerLinks.Webster.hasTotal_of_finite`: finitely supported bicomplexes have totals.
-/

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

universe v u v' u'

section Total

variable {B : Type u} [Category.{v} B] [Preadditive B]
  (K : HomologicalComplex₂ B (up ℤ) (up ℤ))

/-- A bicomplex with finitely many non-zero entries in each total degree has a total complex in
every category with finite biproducts. -/
theorem hasTotal_of_finite [HasFiniteBiproducts B]
    (h : ∀ n, ∃ s : Finset ℤ, ∀ p ∉ s, IsZero ((K.X p).X (n - p))) : K.HasTotal (up ℤ) := by
  intro n
  obtain ⟨s, hs⟩ := h n
  classical
  let f := K.toGradedObject.mapObjFun (π (up ℤ) (up ℤ) (up ℤ)) n
  let inj : ∀ j, f j ⟶ ⨁ fun p : s => (K.X p.1).X (n - p.1) := fun j =>
    if hj : j.1.1 ∈ s then
      ((K.X j.1.1).XIsoOfEq (show j.1.2 = n - j.1.1 by
        have := j.2
        change j.1.1 + j.1.2 = n at this
        omega)).hom ≫ biproduct.ι (fun p : s => (K.X p.1).X (n - p.1)) ⟨j.1.1, hj⟩
    else 0
  refine ⟨⟨Cofan.mk _ inj, Cofan.IsColimit.mk _
    (fun c => biproduct.desc fun p : s => c.inj ⟨(p.1, n - p.1), add_sub_cancel p.1 n⟩) ?_ ?_⟩⟩
  · rintro c ⟨⟨p, q⟩, hpq⟩
    change p + q = n at hpq
    obtain rfl : q = n - p := by omega
    by_cases hp : p ∈ s
    · simp [inj, hp]
      erw [Category.id_comp, biproduct.ι_desc]
    · exact (hs p hp).eq_of_src _ _
  · intro c m hm
    refine biproduct.hom_ext' _ _ fun p => ?_
    have h' := hm ⟨(p.1, n - p.1), add_sub_cancel p.1 n⟩
    simp [inj] at h'
    erw [biproduct.ι_desc]
    exact (congrArg (· ≫ m) (Category.id_comp _)).symm.trans h'

variable [K.HasTotal (up ℤ)]

/-- The part `(p, q)` of degree `n` of a total complex. -/
def totalPart (p q n : ℤ) (h : p + q = n) : (K.total (up ℤ)).X n ⟶ (K.X p).X q :=
  totalProjection K n p ≫ ((K.X p).XIsoOfEq (show n - p = q by omega)).hom

@[reassoc (attr := simp)]
theorem ι_totalPart_self (p q n : ℤ) (h : p + q = n) :
    K.ιTotal (up ℤ) p q n h ≫ totalPart K p q n h = 𝟙 _ := by
  obtain rfl : q = n - p := by omega
  simp [totalPart]

@[reassoc]
theorem ι_totalPart_ne (p q i j n : ℤ) (h : p + q = n) (h' : i + j = n) (hi : i ≠ p) :
    K.ιTotal (up ℤ) i j n h' ≫ totalPart K p q n h = 0 := by
  rw [totalPart, ← Category.assoc, ιTotal_totalProjection_of_ne K n p i j h' hi, zero_comp]

/-- Two maps into a total complex with finite supports are equal when all their parts are. -/
theorem hom_ext_totalPart {n : ℤ} (hn : ∃ s : Finset ℤ, ∀ p ∉ s, IsZero ((K.X p).X (n - p)))
    {W : B} {f g : W ⟶ (K.total (up ℤ)).X n}
    (hfg : ∀ p q (h : p + q = n), f ≫ totalPart K p q n h = g ≫ totalPart K p q n h) : f = g := by
  obtain ⟨s, hs⟩ := hn
  rw [← Category.comp_id f, ← Category.comp_id g, ← sum_totalProjection_ιTotal K hs,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := hfg p (n - p) (add_sub_cancel p n)
  simp [totalPart] at this
  rw [reassoc_of% this]

/-- The parts of the differential of a total complex. -/
theorem d_totalPart (n m i j i₀ j₀ : ℤ) (hm : n + 1 = m) (hi : i₀ + 1 = i) (hj : j₀ + 1 = j)
    (h : i + j = m) :
    (K.total (up ℤ)).d n m ≫ totalPart K i j m h =
      totalPart K i₀ j n (by omega) ≫ (K.d i₀ i).f j +
        i.negOnePow • (totalPart K i j₀ n (by omega) ≫ (K.X i).d j₀ j) := by
  refine total.hom_ext _ fun p q hpq => ?_
  change p + q = n at hpq
  simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, ι_D₁, ι_D₂]
  rw [d₁_eq _ _ (show (up ℤ).Rel p (p + 1) from rfl) _ _ (show p + 1 + q = m by omega),
    d₂_eq _ _ _ (show (up ℤ).Rel q (q + 1) from rfl) _ (show p + (q + 1) = m by omega),
    Linear.comp_units_smul]
  simp only [Linear.units_smul_comp, Category.assoc]
  congr 1
  · by_cases h₁ : p = i₀
    · obtain rfl := h₁
      obtain rfl : q = j := by omega
      subst hi
      simp
    · rw [ι_totalPart_ne_assoc K i₀ j p q n _ hpq h₁, zero_comp,
        ι_totalPart_ne K i j (p + 1) q m h _ (by omega), comp_zero, smul_zero]
  · by_cases h₁ : p = i
    · obtain rfl := h₁
      obtain rfl : q = j₀ := by omega
      subst hj
      simp [ε₂]
    · rw [ι_totalPart_ne_assoc K i j₀ p q n _ hpq h₁, zero_comp, smul_zero,
        ι_totalPart_ne K i j p (q + 1) m h _ h₁, comp_zero, smul_zero]

variable {K} {L : HomologicalComplex₂ B (up ℤ) (up ℤ)} [L.HasTotal (up ℤ)]

/-- Maps of bicomplexes commute with the parts of the total complexes. -/
theorem map_totalPart (φ : K ⟶ L) (p q n : ℤ) (h : p + q = n) :
    (total.map φ (up ℤ)).f n ≫ totalPart L p q n h = totalPart K p q n h ≫ (φ.f p).f q := by
  refine total.hom_ext _ fun i j h' => ?_
  change i + j = n at h'
  rw [ιTotal_map_assoc]
  by_cases hi : i = p
  · obtain rfl := hi
    obtain rfl : j = q := by omega
    simp
  · rw [ι_totalPart_ne L p q i j n h h' hi, ι_totalPart_ne_assoc K p q i j n h h' hi, comp_zero,
      zero_comp]

end Total

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B]

/-- The values on complexes of a functor with values in complexes have total complexes. -/
class HasTotals (Ψ : A ⥤ CochainComplex B ℤ) [Ψ.Additive] : Prop where
  /-- The value on a complex has a total complex. -/
  hasTotal (X : CochainComplex A ℤ) :
    HomologicalComplex₂.HasTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ)

instance (Ψ : A ⥤ CochainComplex B ℤ) [Ψ.Additive] [HasTotals Ψ] (X : CochainComplex A ℤ) :
    HomologicalComplex₂.HasTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) :=
  HasTotals.hasTotal X

/-- The totalisation of a functor with values in complexes, where the total complexes exist. -/
def finTot (Ψ : A ⥤ CochainComplex B ℤ) [Ψ.Additive] [HasTotals Ψ] :
    CochainComplex A ℤ ⥤ CochainComplex B ℤ where
  obj X := HomologicalComplex₂.total ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ)
  map f := total.map ((Ψ.mapHomologicalComplex (up ℤ)).map f) (up ℤ)
  map_id X := by simp
  map_comp f g := by simp

variable {Ψ : A ⥤ CochainComplex B ℤ} [Ψ.Additive] {Φ : B ⥤ CochainComplex A ℤ} [Φ.Additive]
  [HasTotals Ψ] [HasTotals Φ]

variable {X : CochainComplex A ℤ} {Y : CochainComplex B ℤ}

/-- The component at `Ψ^p(X^i)` of a map out of the totalisation of `Ψ`. -/
abbrev totalLeftPart (f : ∀ n, ((finTot Ψ).obj X).X n ⟶ Y.X n) (i p n : ℤ) (h : i + p = n) :
    (Ψ.obj (X.X i)).X p ⟶ Y.X n :=
  ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) i p n h ≫ f n

/-- The component at `Φ^q(Y^n)` of a map into the totalisation of `Φ`. -/
abbrev totalRightPart (g : ∀ i, X.X i ⟶ ((finTot Φ).obj Y).X i) (i q n : ℤ) (h : n + q = i) :
    X.X i ⟶ (Φ.obj (Y.X n)).X q :=
  g i ≫ totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) n q i h

variable (e : ∀ (p : ℤ) (M : A) (N : B), ((Ψ.obj M).X p ⟶ N) ≃+ (M ⟶ (Φ.obj N).X (-p)))
  (hleft : ∀ (p : ℤ) {M M' : A} (N : B) (a : M ⟶ M') (g : (Ψ.obj M').X p ⟶ N),
    e p M N ((Ψ.map a).f p ≫ g) = a ≫ e p M' N g)
  (hright : ∀ (p : ℤ) (M : A) {N N' : B} (g : (Ψ.obj M).X p ⟶ N) (b : N ⟶ N'),
    e p M N' (g ≫ b) = e p M N g ≫ (Φ.map b).f (-p))
  (hd : ∀ (p : ℤ) (M : A) (N : B) (g : (Ψ.obj M).X (p + 1) ⟶ N),
    e p M N ((Ψ.obj M).d p (p + 1) ≫ g) =
      p.negOnePow • (e (p + 1) M N g ≫ (Φ.obj N).d (-(p + 1)) (-p)))
  (s : Finset ℤ) (hΦ : ∀ (N : B) (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)))

omit [HasTotals Φ] in
include hΦ in
/-- The totalisation of `Φ` has finitely many summands in each degree. -/
theorem finite_rightSupport (Y : CochainComplex B ℤ) (i : ℤ) : ∃ t : Finset ℤ,
    ∀ n ∉ t, IsZero ((((Φ.mapHomologicalComplex (up ℤ)).obj Y).X n).X (i - n)) := by
  refine ⟨s.image (i + ·), fun n hn => ?_⟩
  have := hΦ (Y.X n) (n - i) fun h => hn (Finset.mem_image.2 ⟨n - i, h, by omega⟩)
  rwa [neg_sub] at this

/-- The map into the totalisation of `Φ` with the transposed components. -/
def toRightX (f : ∀ n, ((finTot Ψ).obj X).X n ⟶ Y.X n) (i : ℤ) :
    X.X i ⟶ ((finTot Φ).obj Y).X i :=
  ∑ p ∈ s, e p _ _ (totalLeftPart f i p (i + p) rfl) ≫
    ιTotal ((Φ.mapHomologicalComplex (up ℤ)).obj Y) (up ℤ) (i + p) (-p) i
      (show i + p + -p = i by omega)

include hΦ in
/-- The components of the transposed map. -/
theorem totalRightPart_toRightX (f : ∀ n, ((finTot Ψ).obj X).X n ⟶ Y.X n) (i p n : ℤ)
    (h : i + p = n) :
    totalRightPart (toRightX e s f) i (-p) n (by omega) =
      e p _ _ (totalLeftPart f i p n h) := by
  subst h
  by_cases hp : p ∈ s
  · refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_eq_single_of_mem p hp ?_).trans ?_)
    · intro r _ hr
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (ι_totalPart_ne _ _ _ _ _ _ _ _ (by omega))).trans comp_zero)
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (ι_totalPart_self _ _ _ _ _)).trans (Category.comp_id _))
  · exact (hΦ _ p hp).eq_of_tgt _ _

/-- The map out of the totalisation of `Ψ` with the transposed components. -/
def toLeftX (g : ∀ i, X.X i ⟶ ((finTot Φ).obj Y).X i) (n : ℤ) :
    ((finTot Ψ).obj X).X n ⟶ Y.X n :=
  totalDesc ((Ψ.mapHomologicalComplex (up ℤ)).obj X) fun i p (h : i + p = n) =>
    (e p _ _).symm (totalRightPart g i (-p) n (by omega))

/-- The components of the transposed map. -/
theorem totalLeftPart_toLeftX (g : ∀ i, X.X i ⟶ ((finTot Φ).obj Y).X i) (i p n : ℤ) (h : i + p = n) :
    totalLeftPart (toLeftX e g) i p n h =
      (e p _ _).symm (totalRightPart g i (-p) n (by omega)) :=
  ι_totalDesc _ _ i p h

include hΦ in
theorem toLeftX_toRightX (f : ∀ n, ((finTot Ψ).obj X).X n ⟶ Y.X n) :
    toLeftX e (toRightX e s f) = f := by
  funext n
  refine total.hom_ext _ fun i p h => ?_
  show totalLeftPart (toLeftX e (toRightX e s f)) i p n h = totalLeftPart f i p n h
  exact (totalLeftPart_toLeftX e _ i p n h).trans
    (by rw [totalRightPart_toRightX e s hΦ f i p n h, AddEquiv.symm_apply_apply])

include hΦ in
theorem toRightX_toLeftX (g : ∀ i, X.X i ⟶ ((finTot Φ).obj Y).X i) :
    toRightX e s (toLeftX e g) = g := by
  funext i
  refine hom_ext_totalPart _ (finite_rightSupport s hΦ Y i) fun n q h => ?_
  obtain ⟨p, rfl⟩ : ∃ p, q = -p := ⟨-q, by omega⟩
  show totalRightPart (toRightX e s (toLeftX e g)) i (-p) n h = totalRightPart g i (-p) n h
  exact (totalRightPart_toRightX e s hΦ _ i p n (by omega)).trans
    (by rw [totalLeftPart_toLeftX e g i p n (by omega), AddEquiv.apply_symm_apply])

include hleft hright hd in
/-- The transposes of the two sides of the conditions to be chain maps. -/
theorem homEquiv_leftPart_d (f : ∀ n, ((finTot Ψ).obj X).X n ⟶ Y.X n)
    (g : ∀ i, X.X i ⟶ ((finTot Φ).obj Y).X i)
    (hfg : ∀ i p n (h : i + p = n),
      e p _ _ (totalLeftPart f i p n h) = totalRightPart g i (-p) n (by omega))
    (i p n : ℤ) (h : i + p = n) :
    e p _ _ (ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) i p n h ≫
        (f n ≫ Y.d n (n + 1) - ((finTot Ψ).obj X).d n (n + 1) ≫ f (n + 1))) =
      (g i ≫ ((finTot Φ).obj Y).d i (i + 1) - X.d i (i + 1) ≫ g (i + 1)) ≫
        totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) (n + 1) (-p) (i + 1) (by omega) := by
  let K : HomologicalComplex₂ B (up ℤ) (up ℤ) := (Ψ.mapHomologicalComplex (up ℤ)).obj X
  have hK : ∀ f' : (K.total (up ℤ)).X (n + 1) ⟶ Y.X (n + 1),
      K.ιTotal (up ℤ) i p n h ≫ (K.total (up ℤ)).d n (n + 1) ≫ f' =
        (K.d i (i + 1)).f p ≫ K.ιTotal (up ℤ) (i + 1) p (n + 1)
            (show i + 1 + p = n + 1 by omega) ≫ f' +
          i.negOnePow • ((K.X i).d p (p + 1) ≫ K.ιTotal (up ℤ) i (p + 1) (n + 1)
            (show i + (p + 1) = n + 1 by omega) ≫ f') := fun f' => by
    simp only [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc]
    rw [d₁_eq _ _ (show (up ℤ).Rel i (i + 1) from rfl) _ _ (show i + 1 + p = n + 1 by omega),
      d₂_eq _ _ _ (show (up ℤ).Rel p (p + 1) from rfl) _ (show i + (p + 1) = n + 1 by omega)]
    simp [ε₂]
  have h1 : ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) i p n h ≫
      ((finTot Ψ).obj X).d n (n + 1) ≫ f (n + 1) =
      (Ψ.map (X.d i (i + 1))).f p ≫ totalLeftPart f (i + 1) p (n + 1) (by omega) +
        i.negOnePow • ((Ψ.obj (X.X i)).d p (p + 1) ≫
          totalLeftPart f i (p + 1) (n + 1) (by omega)) :=
    hK (f (n + 1))
  have h2 : ((finTot Φ).obj Y).d i (i + 1) ≫
      totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) (n + 1) (-p) (i + 1) (by omega) =
      totalPart _ n (-p) i (by omega) ≫ (Φ.map (Y.d n (n + 1))).f (-p) +
        (n + 1).negOnePow • (totalPart _ (n + 1) (-(p + 1)) i (by omega) ≫
          (Φ.obj (Y.X (n + 1))).d (-(p + 1)) (-p)) :=
    d_totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) i (i + 1) (n + 1) (-p) n (-(p + 1))
      rfl rfl (by omega) (by omega)
  have hsign : (n + 1).negOnePow = -(i.negOnePow * p.negOnePow) := by
    rw [← h, Int.negOnePow_succ, Int.negOnePow_add]
  have hl : ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) i p n h ≫
      (f n ≫ Y.d n (n + 1) - ((finTot Ψ).obj X).d n (n + 1) ≫ f (n + 1)) =
      totalLeftPart f i p n h ≫ Y.d n (n + 1) -
        ((Ψ.map (X.d i (i + 1))).f p ≫ totalLeftPart f (i + 1) p (n + 1) (by omega) +
          i.negOnePow • ((Ψ.obj (X.X i)).d p (p + 1) ≫
            totalLeftPart f i (p + 1) (n + 1) (by omega))) :=
    (Preadditive.comp_sub _ _ _).trans (congrArg₂ (· - ·) (Category.assoc _ _ _).symm h1)
  have hr : (g i ≫ ((finTot Φ).obj Y).d i (i + 1) - X.d i (i + 1) ≫ g (i + 1)) ≫
      totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) (n + 1) (-p) (i + 1) (by omega) =
      totalRightPart g i (-p) n (by omega) ≫ (Φ.map (Y.d n (n + 1))).f (-p) +
        (n + 1).negOnePow • (totalRightPart g i (-(p + 1)) (n + 1) (by omega) ≫
          (Φ.obj (Y.X (n + 1))).d (-(p + 1)) (-p)) -
        X.d i (i + 1) ≫ totalRightPart g (i + 1) (-p) (n + 1) (by omega) := by
    refine (Preadditive.sub_comp _ _ _).trans (congrArg₂ (· - ·) ?_ (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (g i ≫ ·) h2).trans
      ((Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) (Category.assoc _ _ _).symm ?_)))
    exact (Linear.comp_units_smul _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
  refine ((congrArg (e p _ _) hl).trans ?_).trans hr.symm
  rw [map_sub, map_add, hright, hleft, Units.smul_def i.negOnePow, map_zsmul, hd, hfg i p n h,
    hfg (i + 1) p (n + 1) (by omega), hfg i (p + 1) (n + 1) (by omega), hsign]
  simp only [Units.smul_def, smul_smul, Units.val_neg, Units.val_mul, neg_smul]
  abel

include hleft hright hd hΦ in
/-- The bijection of the adjunction. -/
def totalHomEquiv :
    ((finTot Ψ).obj X ⟶ Y) ≃ (X ⟶ (finTot Φ).obj Y) where
  toFun f :=
    { f := toRightX e s f.f
      comm' := fun i j (hij : i + 1 = j) => by
        subst hij
        refine hom_ext_totalPart _ (finite_rightSupport s hΦ Y (i + 1)) fun m q h => ?_
        obtain ⟨p, rfl⟩ : ∃ p, q = -p := ⟨-q, by omega⟩
        obtain rfl : m = i + p + 1 := by omega
        have h' := homEquiv_leftPart_d e hleft hright hd f.f (toRightX e s f.f)
          (fun i p n h => (totalRightPart_toRightX e s hΦ f.f i p n h).symm) i p (i + p) rfl
        refine sub_eq_zero.1 ((Preadditive.sub_comp _ _ _).symm.trans (h'.symm.trans ?_))
        exact ((e p _ _).map_eq_zero_iff).2 (by
          rw [f.comm (i + p) (i + p + 1), sub_self]
          exact comp_zero) }
  invFun g :=
    { f := toLeftX e g.f
      comm' := fun n m (hnm : n + 1 = m) => by
        subst hnm
        refine total.hom_ext _ fun i p h => ?_
        change i + p = n at h
        have h' := homEquiv_leftPart_d e hleft hright hd (toLeftX e g.f) g.f
          (fun i p n h => by rw [totalLeftPart_toLeftX e g.f i p n h, AddEquiv.apply_symm_apply]) i p n h
        exact sub_eq_zero.1 ((Preadditive.comp_sub _ _ _).symm.trans (((e p _ _).map_eq_zero_iff).1
          (h'.trans ((congrArg (· ≫ _) (sub_eq_zero.2 (g.comm i (i + 1)))).trans zero_comp)))) }
  left_inv f := HomologicalComplex.hom_ext _ _ fun n => congrFun (toLeftX_toRightX e s hΦ f.f) n
  right_inv g := HomologicalComplex.hom_ext _ _ fun n => congrFun (toRightX_toLeftX e s hΦ g.f) n

include hleft hright hd hΦ in
/-- **The adjunction of the totalisations.** -/
def totalAdjunction : finTot Ψ ⊣ finTot Φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => totalHomEquiv e hleft hright hd s hΦ
      homEquiv_naturality_left_symm := fun {X' X Y} a g => by
        refine HomologicalComplex.hom_ext _ _ fun n => total.hom_ext _ fun i p h => ?_
        refine (totalLeftPart_toLeftX e (a ≫ g).f i p n h).trans ?_
        refine Eq.trans ?_ (ιTotal_map_assoc _ _ ((Ψ.mapHomologicalComplex (up ℤ)).map a) (up ℤ)
          i p n h (toLeftX e g.f n)).symm
        refine Eq.trans ?_ (congrArg ((Ψ.map (a.f i)).f p ≫ ·)
          (totalLeftPart_toLeftX e g.f i p n h).symm)
        refine (AddEquiv.symm_apply_eq _).2 (Eq.trans ?_ ((hleft p _ _ _).trans
          (congrArg _ (AddEquiv.apply_symm_apply _ _))).symm)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {X Y Y'} f b => by
        refine HomologicalComplex.hom_ext _ _ fun i =>
          hom_ext_totalPart _ (finite_rightSupport s hΦ Y' i) fun n q h => ?_
        obtain ⟨p, rfl⟩ : ∃ p, q = -p := ⟨-q, by omega⟩
        refine (totalRightPart_toRightX e s hΦ (f ≫ b).f i p n (by omega)).trans ?_
        refine Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (toRightX e s f.f i ≫ ·)
          (map_totalPart ((Φ.mapHomologicalComplex (up ℤ)).map b) n (-p) i h))).trans
            (Category.assoc _ _ _).symm).symm
        refine Eq.trans ?_ (congrArg (· ≫ (Φ.map (b.f n)).f (-p))
          (totalRightPart_toRightX e s hΦ f.f i p n (by omega)).symm)
        refine (congrArg (e p _ _) ?_).trans (hright p _ _ _)
        exact (Category.assoc _ _ _).symm }

end FloerLinks.Webster
