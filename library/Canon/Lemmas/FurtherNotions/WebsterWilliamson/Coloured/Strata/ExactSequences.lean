import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StalkBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient

/-!
# Exact sequences of sheaves off an open substack

The restriction of a sequence of sheaves on the charts of a quotient stack to a closed substack is
exact, if every section that is killed comes locally from the first sheaf, off the open substack.
Let the stalks of two of the sheaves have bases of global classes. Then this is true, if the map
takes some elements of the basis to different elements of the other one, and the others come from
the first sheaf.

## Main definition

* `FurtherNotions.WebsterWilliamson.IsExactOff U f g`: the sequence is exact off an open substack.

## Main results

* `FurtherNotions.WebsterWilliamson.isExactFamily_of_isExactOff`: families of maps of complexes.
* `FurtherNotions.WebsterWilliamson.IsStalkBasis.isExactOff`: exactness in terms of a basis.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

universe w v u

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  [HasSheafify J (ModuleCat.{w} R)] [J.WEqualsLocallyBijective (ModuleCat.{w} R)]
  [J.HasSheafCompose (forget (ModuleCat.{w} R))]
  {P : ObjectProperty C} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X}
  {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Sheaf J (ModuleCat.{w} R)} {s₀ : X₀ ⟶ Y₀} {s₁ : X₁ ⟶ Y₁} {s₂ : X₂ ⟶ Y₂}

/-- The restriction of a sequence of sheaves to a closed part is exact, if the sections in the
kernel come locally from sections of the first sheaf, off the open part. -/
theorem exact_of_isOpenQuotient (h₁ : IsOpenQuotient hP s₁) (h₂ : IsOpenQuotient hP s₂)
    {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {f' : Y₀ ⟶ Y₁} {g' : Y₁ ⟶ Y₂} (hf : s₀ ≫ f' = f ≫ s₁)
    (hg : s₁ ≫ g' = g ≫ s₂) (w : f' ≫ g' = 0)
    (h : ∀ {q : C} (x : X₁.obj.obj (op q)), g.hom.app (op q) x = 0 → ∃ T ∈ J q, ∀ ⦃q' : C⦄
      (e : q' ⟶ q), T e → P q' ∨ ∃ y, f.hom.app (op q') y = X₁.obj.map e.op x) :
    (ShortComplex.mk f' g' w).Exact := by
  have hf' {q : C} (x : X₀.obj.obj (op q)) :
      f'.hom.app _ (s₀.hom.app _ x) = s₁.hom.app _ (f.hom.app _ x) :=
    ConcreteCategory.congr_hom congr(($hf).hom.app (op q)) x
  have hg' {q : C} (x : X₁.obj.obj (op q)) :
      g'.hom.app _ (s₁.hom.app _ x) = s₂.hom.app _ (g.hom.app _ x) :=
    ConcreteCategory.congr_hom congr(($hg).hom.app (op q)) x
  have key {q q' : C} (e : q' ⟶ q) {X Y : Sheaf J (ModuleCat.{w} R)} (f : X ⟶ Y)
      (x : X.obj.obj (op q)) : f.hom.app (op q') (X.obj.map e.op x) =
        Y.obj.map e.op (f.hom.app (op q) x) :=
    ConcreteCategory.congr_hom (f.hom.naturality e.op) x
  have := h₁.epi
  have hs : Sheaf.IsLocallySurjective s₁ := (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  refine exact_of_locally _ fun q y hy ↦ ⟨Presheaf.imageSieve f'.hom y,
    J.transitive (Presheaf.imageSieve_mem J s₁.hom y) _ fun q' e ⟨x, hx⟩ ↦ ?_, fun _ _ h ↦ h⟩
  refine J.transitive ((h₂.app_eq_zero_iff (g.hom.app _ x)).1 ?_) _ fun q₁ e₁ he₁ ↦ ?_
  · rw [← hg', hx]
    exact (key e g' y).trans ((congrArg _ hy).trans (map_zero _))
  have hx₁ : s₁.hom.app _ (X₁.obj.map e₁.op x) = Y₁.obj.map (e₁ ≫ e).op y :=
    (key e₁ s₁ x).trans ((congrArg _ hx).trans
      (ConcreteCategory.congr_hom (Y₁.obj.map_comp e.op e₁.op) y).symm)
  have hx₂ {q₂ : C} (e₂ : q₂ ⟶ q₁) : s₁.hom.app _ (X₁.obj.map e₂.op (X₁.obj.map e₁.op x)) =
      Y₁.obj.map ((e₂ ≫ e₁) ≫ e).op y := by
    rw [key e₂ s₁, hx₁, Category.assoc]
    exact (ConcreteCategory.congr_hom (Y₁.obj.map_comp (e₁ ≫ e).op e₂.op) y).symm
  have h₀ {q₂ : C} (hq : P q₂) (e₂ : q₂ ⟶ q₁) :
      ∃ z, f'.hom.app (op q₂) z = Y₁.obj.map ((e₂ ≫ e₁) ≫ e).op y :=
    ⟨0, (map_zero _).trans ((h₁.app_eq_zero hq _).symm.trans (hx₂ e₂))⟩
  obtain he₁ | he₁ := he₁
  · exact J.superset_covering (fun q₂ e₂ _ ↦ h₀ (hP e₂ he₁) e₂) (J.top_mem q₁)
  · obtain ⟨T, hT, h⟩ := h (X₁.obj.map e₁.op x) ((key e₁ g x).trans he₁)
    refine J.superset_covering (fun q₂ e₂ he₂ ↦ (h e₂ he₂).elim (h₀ · e₂) fun ⟨z, hz⟩ ↦ ?_) hT
    exact ⟨s₀.hom.app _ z, (hf' z).trans ((congrArg _ hz).trans (hx₂ e₂))⟩

end Site

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The sections of a sheaf that are killed by a map come locally from another sheaf, off an open
substack. -/
def IsExactOff (U : OpenPart S) {X₀ X₁ X₂ : Charts.WeilSheaf S F R} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    Prop :=
  ∀ (p : Chart S F) (x : X₁.obj.obj (op p)) (T : PrimeSpectrum p.ring), g.hom.app (op p) x = 0 →
    ∃ (q : Chart S F) (e : q ⟶ p), Chart.IsEtale e ∧
      T ∈ Set.range (PrimeSpectrum.comap e.algHom.toRingHom) ∧
        (q.point ∈ U.1 q.ring ∨ ∃ y, f.hom.app (op q) y = X₁.obj.map e.op x)

theorem IsExactOff.exact {U : OpenPart S} {X₀ X₁ X₂ : Charts.WeilSheaf S F R} {f : X₀ ⟶ X₁}
    {g : X₁ ⟶ X₂} (h : IsExactOff U f g) (w : f ≫ g = 0) : (ShortComplex.mk
      ((cokernel (Charts.extensionByZeroAdjunction F R U).counit).map f)
      ((cokernel (Charts.extensionByZeroAdjunction F R U).counit).map g)
      (by rw [← Functor.map_comp, w, Functor.map_zero])).Exact := by
  let π := cokernel.π (Charts.extensionByZeroAdjunction F R U).counit
  refine exact_of_isOpenQuotient (isOpenQuotient_cokernel_π U X₁) (isOpenQuotient_cokernel_π U X₂)
    (π.naturality f).symm (π.naturality g).symm _ fun {q} x hx ↦ ?_
  refine ⟨⟨fun q' e ↦ q'.point ∈ U.1 q'.ring ∨ ∃ y, f.hom.app (op q') y = X₁.obj.map e.op x, ?_⟩,
    fun T ↦ ?_, fun _ _ h ↦ h⟩
  · rintro q' q'' e h e'
    refine h.imp (Charts.openSubstack_of_hom F U e') fun ⟨y, hy⟩ ↦ ⟨X₀.obj.map e'.op y, ?_⟩
    refine (ConcreteCategory.congr_hom (f.hom.naturality e'.op) y).trans ((congrArg _ hy).trans ?_)
    exact (ConcreteCategory.congr_hom (X₁.obj.map_comp e.op e'.op) x).symm
  · obtain ⟨q', e, he, hT, h⟩ := h q x T hx
    exact ⟨q', e, h, he, hT⟩

section

variable {U : OpenPart S} {X₀ X₁ X₂ X₁' : Charts.WeilSheaf S F R} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂}

theorem IsExactOff.of_iso (e : X₁ ≅ X₁') (h : IsExactOff U (f ≫ e.hom) (e.inv ≫ g)) :
    IsExactOff U f g := fun p x T hx ↦ by
  have h₁ {p : Chart S F} (x : X₁.obj.obj (op p)) :
      e.inv.hom.app (op p) (e.hom.hom.app (op p) x) = x :=
    ConcreteCategory.congr_hom congr(($(e.hom_inv_id)).hom.app (op p)) x
  obtain ⟨q, a, ha, hT, h⟩ := h p (e.hom.hom.app (op p) x) T ((congrArg _ (h₁ x)).trans hx)
  refine ⟨q, a, ha, hT, h.imp_right fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  refine (h₁ _).symm.trans ((congrArg _ (hy.trans ?_)).trans (h₁ _))
  exact (ConcreteCategory.congr_hom (e.hom.hom.naturality a.op) x).symm

variable (f g) in
theorem isExactOff_of_isZero (h : IsZero X₁) : IsExactOff U f g := fun p x T _ ↦ by
  have h₁ {q : Chart S F} (x : X₁.obj.obj (op q)) : x = 0 :=
    congr(($(h.eq_of_src (𝟙 X₁) 0)).hom.app (op q) x)
  exact ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, .inr ⟨0, (h₁ _).trans (h₁ _).symm⟩⟩

/-- The homology of isomorphic complexes. -/
theorem isExactOff_homology_of_iso {j : ℤ} {X Y Z X' : Plus (Charts.WeilSheaf S F R)} (e : X ≅ X')
    {f : Y ⟶ X} {g : X ⟶ Z} (h : IsExactOff U ((Plus.homologyFunctor _ j).map (f ≫ e.hom))
      ((Plus.homologyFunctor _ j).map (e.inv ≫ g))) :
    IsExactOff U ((Plus.homologyFunctor _ j).map f) ((Plus.homologyFunctor _ j).map g) := by
  rw [Functor.map_comp, Functor.map_comp] at h
  exact .of_iso ((Plus.homologyFunctor _ j).mapIso e) h

end

variable {Λ : Type} [Fintype Λ] {X : Λ → Plus (Charts.WeilSheaf S F R)} {f : ∀ I J, X I ⟶ X J}

/-- A family of maps is exact on a closed substack, if it is exact near the points there. -/
theorem isExactFamily_of_isExactOff {U V : OpenPart S} {j : ℤ}
    (h : ∀ J, ∃ I L, (Plus.homologyFunctor _ j).map (f I J) ≫
        (Plus.homologyFunctor _ j).map (f J L) = 0 ∧
      IsExactOff U ((Plus.homologyFunctor _ j).map (f I J))
        ((Plus.homologyFunctor _ j).map (f J L))) :
    IsExactFamily (closedCohomology F R U V false j) f := by
  let κ := cokernel (Charts.extensionByZeroAdjunction F R U).counit
  obtain ⟨_, _⟩ := exact_cokernel_counit (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  have key : IsExactFamily (Plus.homologyFunctor _ j ⋙ κ) f := fun J T x hx ↦ by
    obtain ⟨I, L, w, h⟩ := h J
    obtain ⟨T', π, hπ, y, hy⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).1 (h.exact w) x (hx L)
    exact ⟨T', π, hπ, I, y, hy⟩
  have key' : IsExactFamily (Charts.closedPart F R U false ⋙ Plus.homologyFunctor _ j) f :=
    key.of_iso (fun I ↦ (homologyRightDerivedIso κ j).symm.app (X I)) fun I J ↦
      (homologyRightDerivedIso κ j).inv.naturality (f I J)
  have := (Charts.extensionByZeroAdjunction F R V).rightAdjoint_preservesLimits
  have := (Charts.restrictionAdjunction F R V).leftAdjoint_preservesColimits
  exact key'.comp (Charts.restriction F R V)

section Bases

variable {ℓ : ℕ} {G₀ G₁ G₂ : Charts.WeilSheaf S F R} {ι ι' : Type*} {u : ι → Rˣ}
  {s : ι → ∀ p : Chart S F, G₁.obj.obj (op p)}
  {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} {u' : ι' → Rˣ}
  {s' : ι' → ∀ p : Chart S F, G₂.obj.obj (op p)}
  {N' : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι'}

/-- A map takes sections that vanish near a point to such sections. -/
theorem vanishesAt_map (g : G₁ ⟶ G₂) {p : Chart S F} {x : G₁.obj.obj (op p)}
    {T : PrimeSpectrum p.ring} (h : VanishesAt G₁ x T) : VanishesAt G₂ (g.hom.app (op p) x) T := by
  obtain ⟨q, e, he, hq, h⟩ := h
  exact ⟨q, e, he, hq, (ConcreteCategory.congr_hom (g.hom.naturality e.op) x).symm.trans
    ((congrArg (g.hom.app (op q)) h).trans (map_zero _))⟩

theorem vanishesAt_homologyMap {j : ℤ} {X X₁ X₂ : Plus (Charts.WeilSheaf S F R)} {f : X ⟶ X₂}
    {g : X ⟶ X₁} {e : X₁ ⟶ X₂} (he : g ≫ e = f) {p : Chart S F}
    {x : ((Plus.homologyFunctor _ j).obj X).obj.obj (op p)} {T : PrimeSpectrum p.ring}
    (h : VanishesAt ((Plus.homologyFunctor _ j).obj X₁)
      (((Plus.homologyFunctor _ j).map g).hom.app (op p) x) T) :
    VanishesAt ((Plus.homologyFunctor _ j).obj X₂)
      (((Plus.homologyFunctor _ j).map f).hom.app (op p) x) T := by
  rw [← he, Functor.map_comp]
  exact vanishesAt_map ((Plus.homologyFunctor _ j).map e) h

/-- A map is zero, if it takes a basis to zero. -/
theorem IsStalkBasis.eq_zero (h : IsStalkBasis ℓ G₁ u s N) {g : G₁ ⟶ G₂}
    (hg : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), ∀ i ∈ N T, g.hom.app (op p) (s i p) = 0) :
    g = 0 := by
  ext p x
  refine eq_zero_of_vanishesAt fun T ↦ ?_
  obtain ⟨a, ha⟩ := h.exists_vanishesAt x T
  have h₁ : g.hom.app p (∑ i ∈ N T, a i • s i p.unop) = 0 := by
    rw [_root_.map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [map_smul, hg T i hi, smul_zero]
  have h₂ := vanishesAt_map g ha
  rwa [map_sub, h₁, sub_zero] at h₂

/-- Let a map take some sections of a basis to different sections of another one, and the others to
zero. If a combination vanishes in the image, then the coefficients of the former are divisible by
the power of `ℓ`. -/
theorem IsStalkBasis.dvd_of_vanishesAt_map (h : IsStalkBasis ℓ G₂ u' s' N') (g : G₁ ⟶ G₂)
    {p : Chart S F} {T : PrimeSpectrum p.ring} {J : Finset ι} {P : ι → Prop} {φ : ι → ι'} (ε : Rˣ)
    (h₀ : ∀ i ∈ J, ¬ P i → g.hom.app (op p) (s i p) = 0)
    (h₁ : ∀ i ∈ J, P i → φ i ∈ N' T ∧ g.hom.app (op p) (s i p) = (ε : R) • s' (φ i) p)
    (h₂ : ∀ i ∈ J, P i → ∀ j ∈ J, P j → φ i = φ j → i = j) {a : ι → R}
    (ha : VanishesAt G₂ (g.hom.app (op p) (∑ i ∈ J, a i • s i p)) T) {i : ι} (hi : i ∈ J)
    (hi' : P i) : (ℓ : R) ^ p.level ∣ a i := by
  classical
  let b (j : ι') : R := ∑ i ∈ J with P i ∧ φ i = j, ε * a i
  have hb : g.hom.app (op p) (∑ i ∈ J, a i • s i p) = ∑ j ∈ N' T, b j • s' j p := by
    have h₃ : ∑ i ∈ J with P i, ((ε : R) * a i) • s' (φ i) p = ∑ j ∈ N' T, b j • s' j p := by
      rw [← Finset.sum_fiberwise_of_maps_to fun i hi ↦
        (h₁ i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.filter_filter, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2.2]
    rw [← h₃, Finset.sum_filter, _root_.map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul]
    split_ifs with hP
    · rw [(h₁ i hi hP).2, smul_smul, mul_comm]
    · rw [h₀ i hi hP, smul_zero]
  rw [hb] at ha
  have := (h.vanishesAt_iff b T).1 ha (φ i) (h₁ i hi hi').1
  have hbi : b (φ i) = ε * a i := by
    refine (Finset.sum_eq_single i (fun j hj hji ↦ ?_) fun h ↦ ?_)
    · obtain ⟨hj, hj', hji'⟩ := Finset.mem_filter.1 hj
      exact (hji (h₂ j hj hj' i hi hi' hji')).elim
    · exact (h (Finset.mem_filter.2 ⟨hi, hi', rfl⟩)).elim
  rw [hbi] at this
  exact (Units.dvd_mul_left).1 this

/-- Exactness in terms of a basis. -/
theorem IsStalkBasis.isExactOff (h : IsStalkBasis ℓ G₁ u s N) {U : OpenPart S} {f : G₀ ⟶ G₁}
    {g : G₁ ⟶ G₂} (hfg : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring),
      (∃ (q : Chart S F) (e : q ⟶ p), Chart.IsEtale e ∧
        T ∈ Set.range (PrimeSpectrum.comap e.algHom.toRingHom) ∧ q.point ∈ U.1 q.ring) ∨
      ∀ a : ι → R, VanishesAt G₂ (g.hom.app (op p) (∑ i ∈ N T, a i • s i p)) T →
        ∀ i ∈ N T, (∃ y, f.hom.app (op p) y = s i p) ∨ (ℓ : R) ^ p.level ∣ a i) :
    IsExactOff U f g := fun p x T hx ↦ by
  obtain ⟨q, e, he, hT, hq⟩ | hT := hfg T
  · exact ⟨q, e, he, hT, .inl hq⟩
  obtain ⟨a, ha⟩ := h.exists_vanishesAt x T
  have ha' : VanishesAt G₂ (g.hom.app (op p) (∑ i ∈ N T, a i • s i p)) T := by
    have h₁ := vanishesAt_map g ha
    rw [map_sub, hx, zero_sub] at h₁
    exact (vanishing G₂ T).neg_mem_iff.1 h₁
  have key (i : ι) (hi : i ∈ N T) : ∃ y, f.hom.app (op p) y = a i • s i p := by
    obtain ⟨y, hy⟩ | ⟨c, hc⟩ := hT a ha' i hi
    · exact ⟨a i • y, by rw [map_smul, hy]⟩
    · exact ⟨0, by rw [map_zero, hc, mul_comm, mul_smul, h.smul_eq_zero, smul_zero]⟩
  choose! y hy using key
  obtain ⟨q, e, he, hq, h⟩ := ha
  refine ⟨q, e, he, hq, .inr ⟨G₀.obj.map e.op (∑ i ∈ N T, y i), ?_⟩⟩
  rw [map_sub, sub_eq_zero] at h
  refine (ConcreteCategory.congr_hom (f.hom.naturality e.op) _).trans (.trans ?_ h.symm)
  refine congrArg (G₁.obj.map e.op) ?_
  exact (_root_.map_sum (f.hom.app (op p)).hom _ _).trans (Finset.sum_congr rfl hy)

end Bases

end FurtherNotions.WebsterWilliamson
