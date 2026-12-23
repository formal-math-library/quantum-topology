import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.LinearPart
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalSection

/-!
# Coordinates near the unit of a commutative group scheme

Let `j : Spec B → A` be an affine chart of a commutative group scheme around its unit, `ε` the
point of `B` of the unit and `m` its ideal.  The points of `A` with values in `T` that are `1`
modulo an ideal `I` of nilpotents come from the chart with coordinates in `I`, and multiplication
adds the coordinates up to products of a coordinate of each factor.

## Main definitions

* `AlgebraicGeometry.congruenceUnit`: the points that are `1` modulo an ideal.
* `AlgebraicGeometry.UnitChart.coordinates`: their coordinates.

## Main results

* `Algebra.TensorProduct.exists_lift_expansion`: a function of a pair of points near one point,
  up to products, is determined by its restrictions to the two axes.
* `AlgebraicGeometry.UnitChart.exists_coord_mul`: multiplication in coordinates.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal
open scoped TensorProduct MonObj

namespace Algebra.TensorProduct

variable {k : Type u} [CommRing k] {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] (π : B →ₐ[k] C) (hπ : Function.Surjective π) (e : C →ₐ[k] k)

include hπ in
/-- A function of two variables is the sum of its restrictions to the axes, minus its value at the
base point, plus products of functions of one variable vanishing at the base point. -/
theorem exists_lift_expansion (w : C ⊗[k] C) :
    ∃ (s : Finset ℕ) (b c : ℕ → B), (∀ i, e (π (b i)) = 0 ∧ e (π (c i)) = 0) ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] (f g : C →ₐ[k] T),
        lift f g (fun _ _ => Commute.all _ _) w =
          lift f ((Algebra.ofId k T).comp e) (fun _ _ => Commute.all _ _) w +
            lift ((Algebra.ofId k T).comp e) g (fun _ _ => Commute.all _ _) w -
            lift ((Algebra.ofId k T).comp e) ((Algebra.ofId k T).comp e)
              (fun _ _ => Commute.all _ _) w +
            ∑ i ∈ s, f (π (b i)) * g (π (c i)) := by
  classical
  obtain ⟨S, hS⟩ := _root_.TensorProduct.exists_finset (R := k) w
  let σ : C → B := fun c => (hπ c).choose - algebraMap k B (e c)
  have hσ : ∀ c, π (σ c) = c - algebraMap k C (e c) := fun c => by
    simp only [σ, map_sub, AlgHom.commutes, (hπ c).choose_spec]
  let q : ℕ → C × C := fun i => if h : i < S.card then (S.equivFin.symm ⟨i, h⟩ : C × C) else 0
  refine ⟨Finset.range S.card, fun i => σ (q i).1, fun i => σ (q i).2,
    fun i => ⟨by simp [hσ], by simp [hσ]⟩, fun T _ _ f g => ?_⟩
  have hsum : ∀ F : C × C → T, ∑ i ∈ Finset.range S.card, F (q i) = ∑ p ∈ S, F p := fun F => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (q i)), ← Finset.sum_coe_sort S F,
      ← S.equivFin.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp [q]
  rw [hsum fun p => f (π (σ p.1)) * g (π (σ p.2)), hS]
  simp only [map_sum, lift_tmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hσ, map_sub, AlgHom.commutes, AlgHom.comp_apply, Algebra.ofId_apply]
  ring

end Algebra.TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {T : Type u} [CommRing T] [Algebra k T]

/-- The points that are `1` modulo an ideal. -/
def congruenceUnit (A : Over (Spec (CommRingCat.of k))) [GrpObj A] (I : Ideal T) :
    Submonoid ((Spec (.of T)).asOver (Spec (.of k)) ⟶ A) where
  carrier := {t | algHomEquivSpec (Ideal.Quotient.mkₐ k I) ≫ t = 1}
  one_mem' := MonObj.comp_one _
  mul_mem' {a b} ha hb := by
    change _ ≫ (a * b) = 1
    rw [MonObj.comp_mul, ha, hb, mul_one]

/-- Points that are `1` modulo a nil ideal are close to `1`. -/
theorem isClose_one_of_mem_congruenceUnit {I : Ideal T} (hI : I ≤ nilradical T)
    {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : t ∈ congruenceUnit A I) :
    IsClose t 1 := by
  have e : (Ideal.Quotient.factorₐ k hI).comp (Ideal.Quotient.mkₐ k I) =
      Ideal.Quotient.mkₐ k (nilradical T) := AlgHom.ext fun _ => rfl
  change algHomEquivSpec _ ≫ t = algHomEquivSpec _ ≫ 1
  rw [← e, algHomEquivSpec_comp_assoc, ht, MonObj.comp_one, MonObj.comp_one]

/-- A nilpotent ideal consists of nilpotent elements. -/
theorem le_nilradical_of_isNilpotent {I : Ideal T} (hI : IsNilpotent I) : I ≤ nilradical T :=
  fun x hx => by
    obtain ⟨n, hn⟩ := hI
    have h := Ideal.pow_mem_pow hx n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
    exact mem_nilradical.2 ⟨n, h⟩

/-- A chart of a group scheme around its unit. -/
structure UnitChart (A : Over (Spec (CommRingCat.of k))) [GrpObj A] (B : Type u) [CommRing B]
    [Algebra k B] where
  /-- The inclusion. -/
  map : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A
  /-- It is an open immersion. -/
  isOpenImmersion : IsOpenImmersion map.left
  /-- The point of the unit. -/
  unit : B →ₐ[k] k
  /-- It is the unit. -/
  unit_map : algHomEquivSpec unit ≫ map = 1

namespace UnitChart

variable {B : Type u} [CommRing B] [Algebra k B] (χ : UnitChart A B)

/-- The unit with values in `T` in the chart. -/
theorem one_eq : (1 : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) =
    algHomEquivSpec ((Algebra.ofId k T).comp χ.unit) ≫ χ.map := by
  rw [algHomEquivSpec_comp_assoc, χ.unit_map, MonObj.comp_one]

/-- Points of the chart are given by one map of algebras. -/
theorem algHom_ext {f g : B →ₐ[k] T}
    (h : algHomEquivSpec f ≫ χ.map = algHomEquivSpec g ≫ χ.map) : f = g := by
  have := χ.isOpenImmersion
  have : Mono χ.map := Over.mono_of_mono_left χ.map
  exact algHomEquivSpec.injective ((cancel_mono χ.map).1 h)

/-- Points close to `1` lie in the chart. -/
theorem exists_algHom {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : IsClose t 1) :
    ∃ f : B →ₐ[k] T, algHomEquivSpec f ≫ χ.map = t :=
  have := χ.isOpenImmersion
  ht.symm.exists_comp_eq χ.map ⟨_, χ.one_eq.symm⟩

/-- The coordinates of a point close to `1`. -/
def coord (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (ht : IsClose t 1) : B →ₐ[k] T :=
  (χ.exists_algHom ht).choose

/-- A point close to `1` is given by its coordinates. -/
theorem coord_map (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (ht : IsClose t 1) :
    algHomEquivSpec (χ.coord t ht) ≫ χ.map = t :=
  (χ.exists_algHom ht).choose_spec

/-- The coordinates are the only map that gives the point. -/
theorem coord_eq {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : IsClose t 1)
    {f : B →ₐ[k] T} (hf : algHomEquivSpec f ≫ χ.map = t) : χ.coord t ht = f :=
  χ.algHom_ext ((χ.coord_map t ht).trans hf.symm)

/-- The coordinates of the image of a point. -/
theorem coord_comp {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (ht : IsClose t 1) (ht') :
    χ.coord (algHomEquivSpec φ ≫ t) ht' = φ.comp (χ.coord t ht) :=
  χ.coord_eq _ (by rw [algHomEquivSpec_comp_assoc, χ.coord_map])

/-- The coordinates of `1`. -/
theorem coord_one (h : IsClose (1 : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) 1) :
    χ.coord 1 h = (Algebra.ofId k T).comp χ.unit :=
  χ.coord_eq h χ.one_eq.symm

/-- The coordinates of a point equal to `1`. -/
theorem coord_of_eq_one {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (e : t = 1)
    (ht : IsClose t 1) : χ.coord t ht = (Algebra.ofId k T).comp χ.unit := by
  subst e
  exact χ.coord_one ht

/-- Coordinates of points that are `1` modulo `I` lie in `I`. -/
theorem coord_mem {I : Ideal T} {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : IsClose t 1)
    (hmem : t ∈ congruenceUnit A I) {a : B} (ha : χ.unit a = 0) : χ.coord t ht a ∈ I := by
  have e : (Ideal.Quotient.mkₐ k I).comp (χ.coord t ht) =
      (Algebra.ofId k (T ⧸ I)).comp χ.unit := χ.algHom_ext (by
    rw [algHomEquivSpec_comp_assoc, χ.coord_map, ← χ.one_eq]
    exact hmem)
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun e a).trans ?_)
  rw [AlgHom.comp_apply, ha, map_zero]

/-- A point given by coordinates vanishing modulo `I` is `1` modulo `I`. -/
theorem mem_congruenceUnit_of_coord {I : Ideal T} {f : B →ₐ[k] T}
    (hf : ∀ a, χ.unit a = 0 → f a ∈ I) : algHomEquivSpec f ≫ χ.map ∈ congruenceUnit A I := by
  change algHomEquivSpec _ ≫ _ ≫ χ.map = 1
  rw [← algHomEquivSpec_comp_assoc, χ.one_eq]
  congr 2
  refine AlgHom.ext fun a => ?_
  have h := hf (a - algebraMap k B (χ.unit a)) (by simp)
  rw [map_sub, AlgHom.commutes, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h
  simpa using h

/-- Coordinates of points that are `1` modulo `I` kill the powers of the ideal of the unit that
`I` kills. -/
theorem coord_eq_zero_of_mem_pow {I : Ideal T} {N : ℕ} (hI : I ^ N = ⊥)
    {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : IsClose t 1)
    (hmem : t ∈ congruenceUnit A I) {a : B} (ha : a ∈ RingHom.ker χ.unit ^ N) :
    χ.coord t ht a = 0 := by
  have hmap : (RingHom.ker χ.unit).map (χ.coord t ht).toRingHom ≤ I :=
    Ideal.map_le_iff_le_comap.2 fun w hw => χ.coord_mem ht hmem hw
  have h := Ideal.pow_right_mono hmap N
    (Ideal.map_pow (χ.coord t ht).toRingHom (RingHom.ker χ.unit) N ▸ Ideal.mem_map_of_mem _ ha)
  rwa [hI, Ideal.mem_bot] at h

include χ in
/-- Two points close to `1` are `1` modulo one nilpotent ideal. -/
theorem exists_congruenceUnit [IsNoetherianRing B]
    {x y : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (hx : IsClose x 1) (hy : IsClose y 1) :
    ∃ I : Ideal T, IsNilpotent I ∧ x ∈ congruenceUnit A I ∧ y ∈ congruenceUnit A I := by
  have hfg : (RingHom.ker χ.unit).FG := IsNoetherian.noetherian _
  refine ⟨(RingHom.ker χ.unit).map (χ.coord x hx).toRingHom ⊔
    (RingHom.ker χ.unit).map (χ.coord y hy).toRingHom, ?_, ?_, ?_⟩
  · refine (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.FG.sup (hfg.map _) (hfg.map _))).2 ?_
    refine sup_le ?_ ?_ <;> refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
    · exact χ.coord_mem hx (show x ∈ congruenceUnit A (nilradical T) from
        Eq.trans hx (MonObj.comp_one _)) ha
    · exact χ.coord_mem hy (show y ∈ congruenceUnit A (nilradical T) from
        Eq.trans hy (MonObj.comp_one _)) ha
  · exact Eq.mp (congrArg (· ∈ congruenceUnit A _) (χ.coord_map x hx))
      (χ.mem_congruenceUnit_of_coord fun a ha =>
        Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  · exact Eq.mp (congrArg (· ∈ congruenceUnit A _) (χ.coord_map y hy))
      (χ.mem_congruenceUnit_of_coord fun a ha =>
        Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha))

/-- **Multiplication in coordinates**: on points that are `1` modulo a nilpotent ideal a coordinate
of a product is the sum of those of the factors plus products of coordinates of the two. -/
theorem exists_coord_mul {I : Ideal T} (hI : IsNilpotent I) {a : B} (ha : χ.unit a = 0) :
    ∃ (s : Finset ℕ) (b c : ℕ → B), (∀ i, χ.unit (b i) = 0 ∧ χ.unit (c i) = 0) ∧
      ∀ (x y : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (hx : IsClose x 1) (hy : IsClose y 1)
        (hxy : IsClose (x * y) 1), x ∈ congruenceUnit A I → y ∈ congruenceUnit A I →
        χ.coord (x * y) hxy a = χ.coord x hx a + χ.coord y hy a +
          ∑ i ∈ s, χ.coord x hx (b i) * χ.coord y hy (c i) := by
  obtain ⟨N, hN⟩ := hI
  let m : Ideal B := RingHom.ker χ.unit
  let C := B ⧸ m ^ (N + 1)
  let π : B →ₐ[k] C := Ideal.Quotient.mkₐ k _
  have hm : m ^ (N + 1) ≤ m := Ideal.pow_le_self N.succ_ne_zero
  let e : C →ₐ[k] k := Ideal.Quotient.liftₐ _ χ.unit fun z hz => hm hz
  have he : ∀ z, e (π z) = χ.unit z := fun z => rfl
  let u₁ := algHomEquivSpec ((Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] C).comp π) ≫ χ.map
  let u₂ := algHomEquivSpec ((Algebra.TensorProduct.includeRight : C →ₐ[k] C ⊗[k] C).comp π) ≫
    χ.map
  have hnil : ∀ z, χ.unit z = 0 → IsNilpotent (π z) := fun z hz => ⟨N + 1, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hz _)⟩
  have hu₁ : u₁ ∈ congruenceUnit A (nilradical (C ⊗[k] C)) :=
    χ.mem_congruenceUnit_of_coord fun z hz => mem_nilradical.2
      ((hnil z hz).map (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] C))
  have hu₂ : u₂ ∈ congruenceUnit A (nilradical (C ⊗[k] C)) :=
    χ.mem_congruenceUnit_of_coord fun z hz => mem_nilradical.2
      ((hnil z hz).map (Algebra.TensorProduct.includeRight : C →ₐ[k] C ⊗[k] C))
  have hu : IsClose (u₁ * u₂) 1 :=
    isClose_one_of_mem_congruenceUnit le_rfl (mul_mem hu₁ hu₂)
  let Δ : B →ₐ[k] C ⊗[k] C := χ.coord (u₁ * u₂) hu
  obtain ⟨s, b, c, hbc, hexp⟩ :=
    Algebra.TensorProduct.exists_lift_expansion π Ideal.Quotient.mk_surjective e (Δ a)
  refine ⟨s, b, c, fun i => by simpa only [he] using hbc i, fun x y hx hy hxy hxI hyI => ?_⟩
  have hd : ∀ (t) (ht : IsClose t 1), t ∈ congruenceUnit A I →
      ∃ f : C →ₐ[k] T, f.comp π = χ.coord t ht := fun t ht htI => by
    exact ⟨Ideal.Quotient.liftₐ _ (χ.coord t ht) fun z hz => χ.coord_eq_zero_of_mem_pow
      (by rw [pow_succ, hN, Ideal.zero_eq_bot, Ideal.bot_mul]) ht htI hz,
      AlgHom.ext fun z => rfl⟩
  obtain ⟨f, hf⟩ := hd x hx hxI
  obtain ⟨g, hg⟩ := hd y hy hyI
  -- a pair of points is the image of the universal pair
  have hpair : ∀ {T' : Type u} [CommRing T'] [Algebra k T'] (f g : C →ₐ[k] T')
      (hc : IsClose (algHomEquivSpec (f.comp π) ≫ χ.map *
        algHomEquivSpec (g.comp π) ≫ χ.map) 1),
      χ.coord _ hc a = Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) (Δ a) := by
    intro T' _ _ f g hc
    refine DFunLike.congr_fun (χ.coord_eq hc (f := (Algebra.TensorProduct.lift f g
      (fun _ _ => Commute.all _ _)).comp Δ) ?_) a
    rw [algHomEquivSpec_comp_assoc, χ.coord_map, MonObj.comp_mul, ← algHomEquivSpec_comp_assoc,
      ← algHomEquivSpec_comp_assoc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
      Algebra.TensorProduct.lift_comp_includeLeft]
    congr 4
    exact AlgHom.ext fun z => by simp
  let e' : C →ₐ[k] T := (Algebra.ofId k T).comp e
  have he' : algHomEquivSpec (e'.comp π) ≫ χ.map = 1 := χ.one_eq.symm
  have hpx : algHomEquivSpec (f.comp π) ≫ χ.map = x := by rw [hf, χ.coord_map]
  have hpy : algHomEquivSpec (g.comp π) ≫ χ.map = y := by rw [hg, χ.coord_map]
  have key : ∀ (F G : C →ₐ[k] T) (z : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (hz : IsClose z 1),
      algHomEquivSpec (F.comp π) ≫ χ.map * algHomEquivSpec (G.comp π) ≫ χ.map = z →
      Algebra.TensorProduct.lift F G (fun _ _ => Commute.all _ _) (Δ a) = χ.coord z hz a := by
    intro F G z hz e
    subst e
    exact (hpair F G hz).symm
  have h1 : IsClose (1 : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) 1 := .refl _
  have h₁ := key f g (x * y) hxy (by rw [hpx, hpy])
  have h₂ := key f e' x hx (by rw [hpx, he', mul_one])
  have h₃ := key e' g y hy (by rw [hpy, he', one_mul])
  have h₄ := key e' e' 1 h1 (by rw [he', one_mul])
  rw [← h₁, hexp T f g, h₂, h₃, h₄, χ.coord_one h1, ← hf, ← hg]
  simp [ha]

/-- **The coordinates** of the points that are `1` modulo a nilpotent ideal. -/
def coordinates {I : Ideal T} (hI : IsNilpotent I) [IsCommMonObj A] :
    InfinitesimalCoordinates (congruenceUnit A I) (RingHom.ker χ.unit) I where
  coord t := (χ.coord t.1 (isClose_one_of_mem_congruenceUnit
    (le_nilradical_of_isNilpotent hI) t.2)).toRingHom
  coord_mem t _ ha := χ.coord_mem _ t.2 ha
  coord_one a ha := (DFunLike.congr_fun (χ.coord_one _) a).trans (by
    rw [AlgHom.comp_apply, show χ.unit a = 0 from ha, map_zero])
  coord_mul a ha :=
    let ⟨s, b, c, hbc, h⟩ := χ.exists_coord_mul hI ha
    ⟨s, b, c, hbc, fun x y => h x.1 y.1 _ _ _ x.2 y.2⟩

/-- The coordinates are the coordinates in the chart. -/
theorem coordinates_coord {I : Ideal T} (hI : IsNilpotent I) [IsCommMonObj A]
    (t : congruenceUnit A I) (a : B) :
    (χ.coordinates hI).coord t a = χ.coord t.1 (isClose_one_of_mem_congruenceUnit
      (le_nilradical_of_isNilpotent hI) t.2) a :=
  rfl

end UnitChart

end AlgebraicGeometry

end
