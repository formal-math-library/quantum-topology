import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.SectionDefect

/-!
# Splitting the defect of a local lift

In characteristic zero the defect of a local lift over an open of parameters is, on the
points that are `1` modulo a nilpotent ideal, a sum of products of a coordinate of each point with
coefficients depending on the parameter; so it is the coboundary of the linear coefficient of its
sums along the powers, a natural nilpotent function of a point and a parameter.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.NearSection.split`: that function.

## Main results

* `AlgebraicGeometry.SchemeTorsor.NearSection.defect_eq_split`: the defect is its coboundary.
* `AlgebraicGeometry.SchemeTorsor.NearSection.map_split`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor.NearSection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {A V : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {O : V.left.Opens}
  (N : E.NearSection e₀ O) (Φ : E.Addition e₀) {T T' : Type u} [CommRing T] [Algebra k T]
  [Algebra ℚ T] [CommRing T'] [Algebra k T'] [Algebra ℚ T']
  {B : Type u} [CommRing B] [Algebra k B] [IsNoetherianRing B] (χ : UnitChart A B)
  (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B]
  [Algebra ℚ T] in
/-- The coordinates of a point that is `1` modulo an ideal with vanishing `M`-th power factor
through the `M`-th neighbourhood of the unit. -/
theorem exists_truncatedCoord {I : Ideal T} (hI : IsNilpotent I) {M : ℕ} (hM : I ^ M = ⊥)
    (x : congruenceUnit A I) :
    ∃ f : (B ⧸ RingHom.ker χ.unit ^ M) →ₐ[k] T, f.comp (Ideal.Quotient.mkₐ k _) =
      χ.coord x.1 (isClose_closeUnit (inclusionClose hI x)) :=
  ⟨Ideal.Quotient.liftₐ _ _ fun _ hz =>
    χ.coord_eq_zero_of_mem_pow hM (isClose_closeUnit (inclusionClose hI x)) x.2 hz,
    AlgHom.ext fun _ => rfl⟩

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B]
  [Algebra ℚ T] [Algebra ℚ T'] in
/-- The image of a point given in the chart is given by the composed coordinates. -/
theorem pullClose_chart (φ : T →ₐ[k] T') (g : B →ₐ[k] T)
    (hg : algHomEquivSpec g ≫ χ.map ∈ closeUnit A T) {t : closeUnit A T'}
    (h : φ.comp g = χ.coord t.1 (isClose_closeUnit t)) :
    pullClose φ ⟨algHomEquivSpec g ≫ χ.map, hg⟩ = t :=
  Subtype.ext ((algHomEquivSpec_comp_assoc φ g χ.map).symm.trans
    (by rw [h, χ.coord_map]))

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- The defect at points with coordinates is the image of the defect at any points that map to
them. -/
theorem defect_eq_map (φ : T →ₐ[k] T') {g₁ g₂ : B →ₐ[k] T}
    (h₁ : algHomEquivSpec g₁ ≫ χ.map ∈ closeUnit A T)
    (h₂ : algHomEquivSpec g₂ ≫ χ.map ∈ closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O)
    {x y : closeUnit A T'} (hx : φ.comp g₁ = χ.coord x.1 (isClose_closeUnit x))
    (hy : φ.comp g₂ = χ.coord y.1 (isClose_closeUnit y))
    {w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ V} (hw : algHomEquivSpec φ ≫ v = w)
    (hwO : ∀ z, w.left z ∈ O) :
    N.defect Φ x y w hwO = φ (N.defect Φ ⟨_, h₁⟩ ⟨_, h₂⟩ v hv) := by
  subst hw
  rw [N.map_defect Φ φ _ _ v hv hwO, pullClose_chart χ φ g₁ h₁ hx,
    pullClose_chart χ φ g₂ h₂ hy]

omit [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- The defect at the points that are `1` modulo an ideal is the image of one element on the
neighbourhood of the unit in both points. -/
theorem exists_defect_expansion {I : Ideal T} (hI : IsNilpotent I) {M : ℕ}
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O)
    (f : congruenceUnit A I → (B ⧸ RingHom.ker χ.unit ^ M) →ₐ[k] T)
    (hf : ∀ x, (f x).comp (Ideal.Quotient.mkₐ k _) =
      χ.coord x.1 (isClose_closeUnit (inclusionClose hI x))) :
    ∃ (J : Type u) (S : Finset J) (r : J → T)
      (w : J → (B ⧸ RingHom.ker χ.unit ^ M) ⊗[k] (B ⧸ RingHom.ker χ.unit ^ M)),
      ∀ x y, N.defect Φ (inclusionClose hI x) (inclusionClose hI y) v hv =
        ∑ p ∈ S, r p *
          Algebra.TensorProduct.lift (f x) (f y) (fun _ _ => Commute.all _ _) (w p) := by
  let C := B ⧸ RingHom.ker χ.unit ^ M
  let π : B →ₐ[k] C := Ideal.Quotient.mkₐ k _
  let T₀ := T ⊗[k] (C ⊗[k] C)
  let _ : Algebra ℚ T₀ := ((algebraMap k T₀).comp (algebraMap ℚ k)).toAlgebra
  let i : C ⊗[k] C →ₐ[k] T₀ := Algebra.TensorProduct.includeRight
  let inl : T →ₐ[k] T₀ := Algebra.TensorProduct.includeLeft
  let v₀ := algHomEquivSpec (T := T₀) inl ≫ v
  have hv₀ : ∀ z, v₀.left z ∈ O := fun z => hv _
  have hnil : ∀ z, χ.unit z = 0 → IsNilpotent (π z) := fun z hz => ⟨M, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hz _)⟩
  let g₁ : B →ₐ[k] T₀ := (i.comp Algebra.TensorProduct.includeLeft).comp π
  let g₂ : B →ₐ[k] T₀ := (i.comp Algebra.TensorProduct.includeRight).comp π
  have hg₁ : algHomEquivSpec g₁ ≫ χ.map ∈ closeUnit A T₀ :=
    χ.mem_congruenceUnit_of_coord fun z hz => mem_nilradical.2
      ((hnil z hz).map (i.comp Algebra.TensorProduct.includeLeft).toRingHom)
  have hg₂ : algHomEquivSpec g₂ ≫ χ.map ∈ closeUnit A T₀ :=
    χ.mem_congruenceUnit_of_coord fun z hz => mem_nilradical.2
      ((hnil z hz).map (i.comp Algebra.TensorProduct.includeRight).toRingHom)
  obtain ⟨S, hS⟩ := _root_.TensorProduct.exists_finset (R := k)
    (N.defect Φ ⟨_, hg₁⟩ ⟨_, hg₂⟩ v₀ hv₀)
  refine ⟨T × (C ⊗[k] C), S, fun p => p.1, fun p => p.2, fun x y => ?_⟩
  let ψ : T₀ →ₐ[k] T := Algebra.TensorProduct.lift (AlgHom.id k T)
    (Algebra.TensorProduct.lift (f x) (f y) (fun _ _ => Commute.all _ _))
    fun _ _ => Commute.all _ _
  have hψ : ∀ w, ψ (i w) =
      Algebra.TensorProduct.lift (f x) (f y) (fun _ _ => Commute.all _ _) w := fun w =>
    (Algebra.TensorProduct.lift_tmul _ _ _ (1 : T) w).trans
      (by rw [_root_.map_one, one_mul])
  have hv' : algHomEquivSpec ψ ≫ v₀ = v := by
    rw [← algHomEquivSpec_comp_assoc, Algebra.TensorProduct.lift_comp_includeLeft]
    rw [algHomEquivSpec_id, Category.id_comp]
  have hx : ψ.comp g₁ = χ.coord x.1 (isClose_closeUnit (inclusionClose hI x)) := by
    rw [← hf x]
    exact AlgHom.ext fun z => (hψ _).trans
      (DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft (f x) (f y)
        fun _ _ => Commute.all _ _) (π z))
  have hy : ψ.comp g₂ = χ.coord y.1 (isClose_closeUnit (inclusionClose hI y)) := by
    rw [← hf y]
    exact AlgHom.ext fun z => (hψ _).trans
      (DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight (f x) (f y)
        fun _ _ => Commute.all _ _) (π z))
  rw [N.defect_eq_map Φ χ ψ hg₁ hg₂ v₀ hv₀ (x := inclusionClose hI x) (y := inclusionClose hI y)
    hx hy hv' hv, hS, map_sum]
  exact Finset.sum_congr rfl fun p _ => Algebra.TensorProduct.lift_tmul _ _ _ _ _

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsNoetherianRing B] [Algebra ℚ T] in
/-- A function of two points given by one element on the neighbourhood of the unit and vanishing
when a point is `1` is a sum of products of coordinates. -/
theorem isBilinearCombination_of_expansion {I : Ideal T} (hI : IsNilpotent I) {M : ℕ}
    (hM : M ≠ 0) (f : congruenceUnit A I → (B ⧸ RingHom.ker χ.unit ^ M) →ₐ[k] T)
    (hf : ∀ x, (f x).comp (Ideal.Quotient.mkₐ k _) =
      χ.coord x.1 (isClose_closeUnit (inclusionClose hI x)))
    {J : Type u} (S : Finset J) (r : J → T)
    (w : J → (B ⧸ RingHom.ker χ.unit ^ M) ⊗[k] (B ⧸ RingHom.ker χ.unit ^ M))
    {g : congruenceUnit A I → congruenceUnit A I → T}
    (hg : ∀ x y, g x y = ∑ p ∈ S, r p *
      Algebra.TensorProduct.lift (f x) (f y) (fun _ _ => Commute.all _ _) (w p))
    (hl : ∀ x, g 1 x = 0) (hr : ∀ x, g x 1 = 0) :
    (χ.coordinates hI).IsBilinearCombination g := by
  classical
  let π : B →ₐ[k] B ⧸ RingHom.ker χ.unit ^ M := Ideal.Quotient.mkₐ k _
  let e : (B ⧸ RingHom.ker χ.unit ^ M) →ₐ[k] k := Ideal.Quotient.liftₐ _ χ.unit fun _ hz =>
    Ideal.pow_le_self hM hz
  have hfx : ∀ (x : congruenceUnit A I) (a : B), f x (π a) = χ.coord x.1
      (isClose_one_of_mem_congruenceUnit (le_nilradical_of_isNilpotent hI) x.2) a :=
    fun x a => DFunLike.congr_fun (hf x) a
  have he : ∀ z, e (π z) = χ.unit z := fun z => Ideal.Quotient.lift_mk _ _ _
  have hone : f 1 = (Algebra.ofId k T).comp e := Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun z => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hfx 1 z, he z,
      χ.coord_of_eq_one (OneMemClass.coe_one _), AlgHom.comp_apply]
  choose s b c hbc hexp using fun p : J =>
    Algebra.TensorProduct.exists_lift_expansion π Ideal.Quotient.mk_surjective e (w p)
  let K : Finset (Σ _ : J, ℕ) := S.sigma s
  rcases isEmpty_or_nonempty J with hJ | hJ
  · refine ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => ⟨Ideal.zero_mem _, Ideal.zero_mem _⟩, fun x y => ?_⟩
    rw [hg, Finset.eq_empty_of_isEmpty S]
    simp
  let enc : ℕ → Σ _ : J, ℕ := fun l =>
    if h : l < K.card then (K.equivFin.symm ⟨l, h⟩ : Σ _ : J, ℕ) else ⟨hJ.some, 0⟩
  refine ⟨Finset.range K.card, fun l => r (enc l).1, fun l => b (enc l).1 (enc l).2,
    fun l => c (enc l).1 (enc l).2, fun l => hbc (enc l).1 (enc l).2, fun x y => ?_⟩
  have hsum : ∀ F : (Σ _ : J, ℕ) → T,
      ∑ l ∈ Finset.range K.card, F (enc l) = ∑ q ∈ K, F q := fun F => by
    rw [← Fin.sum_univ_eq_sum_range (fun l => F (enc l)), ← Finset.sum_coe_sort K F,
      ← K.equivFin.symm.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by simp [enc]
  have hz : g x y = g x 1 + g 1 y - g 1 1 +
      ∑ p ∈ S, ∑ l ∈ s p, r p * f x (π (b p l)) * f y (π (c p l)) := by
    simp only [hg, hone, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hexp p T (f x) (f y), mul_add, mul_sub, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hsum fun q => r q.1 *
    (χ.coordinates hI).coord x (b q.1 q.2) * (χ.coordinates hI).coord y (c q.1 q.2),
    Finset.sum_sigma, hz, hl, hr, hl, add_zero, sub_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
  rw [χ.coordinates_coord, χ.coordinates_coord, ← hfx x, ← hfx y]

omit [IsNoetherianRing B] in
include he₀ in
/-- **The defect is a sum of products of coordinates of the two points.** -/
theorem isBilinearCombination_defect {I : Ideal T} (hI : IsNilpotent I)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    (χ.coordinates hI).IsBilinearCombination
      fun x y => N.defect Φ (inclusionClose hI x) (inclusionClose hI y) v hv := by
  obtain ⟨M, hM⟩ := id hI
  have hM' : I ^ (M + 1) = ⊥ := by rw [pow_succ, hM, Ideal.zero_eq_bot, Ideal.bot_mul]
  choose f hf using exists_truncatedCoord χ hI hM'
  obtain ⟨J, S, r, w, h⟩ := N.exists_defect_expansion Φ χ hI v hv f hf
  exact isBilinearCombination_of_expansion χ hI M.succ_ne_zero f hf S r w h
    (fun x => by rw [_root_.map_one, N.defect_one_left Φ he₀])
    fun x => by rw [_root_.map_one, N.defect_one_right Φ he₀]

/-- **The function splitting the defect.** -/
def split (t : closeUnit A T) (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) : T :=
  InfinitesimalCoordinates.splitting (fun a b => N.defect Φ a b v hv) t

include he₀ χ in
/-- The sums of the defect along the powers are polynomial in the exponent. -/
theorem isPolynomialSequence_defect (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    IsPolynomialSequence fun n => ∑ j ∈ Finset.range n, N.defect Φ (t ^ j) t v hv := by
  obtain ⟨I, hI, ht, -⟩ := χ.exists_congruenceUnit (isClose_closeUnit t) (isClose_closeUnit t)
  obtain ⟨P, hP⟩ := ((N.isBilinearCombination_defect Φ χ he₀ hI v hv).isPolynomialSequence _ hI
    ⟨t.1, ht⟩ ⟨t.1, ht⟩).1.sum_range
  refine ⟨P, fun n => (hP n).trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [map_pow]
  rfl

include he₀ χ in
/-- **The defect is the coboundary of the splitting function.** -/
theorem defect_eq_split (s t : closeUnit A T) (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) :
    N.defect Φ s t v hv = N.split Φ s v hv + N.split Φ t v hv - N.split Φ (s * t) v hv := by
  obtain ⟨I, hI, hs, ht⟩ := χ.exists_congruenceUnit (isClose_closeUnit s) (isClose_closeUnit t)
  let emb := inclusionClose (A := A) hI
  have e := (χ.coordinates hI).splitting_mul hI (N.isBilinearCombination_defect Φ χ he₀ hI v hv)
    (fun x y => N.defect_comm Φ he₀ (emb x) (emb y) v hv)
    (fun x y z => by
      rw [map_mul, map_mul]
      exact N.defect_cocycle Φ he₀ (emb x) (emb y) (emb z) v hv) ⟨s.1, hs⟩ ⟨t.1, ht⟩
  have hsp : ∀ z : congruenceUnit A I,
      InfinitesimalCoordinates.splitting (fun a b => N.defect Φ (emb a) (emb b) v hv) z =
        N.split Φ (emb z) v hv := fun z => by
    simp only [split, InfinitesimalCoordinates.splitting, map_pow]
  rw [hsp, hsp, hsp, map_mul] at e
  exact e

include he₀ χ in
/-- The splitting function is nilpotent. -/
theorem isNilpotent_split (t : closeUnit A T) (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) : IsNilpotent (N.split Φ t v hv) :=
  mem_nilradical.1 (linearCoefficient_mem (N.isPolynomialSequence_defect Φ χ he₀ t v hv)
    fun _ => Ideal.sum_mem _ fun _ _ => mem_nilradical.2 (N.isNilpotent_defect Φ _ _ v hv))

include he₀ χ in
/-- **The splitting function is natural.** -/
theorem map_split (φ : T →ₐ[k] T') (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) (hv') :
    φ (N.split Φ t v hv) = N.split Φ (pullClose φ t) (algHomEquivSpec φ ≫ v) hv' := by
  refine (map_linearCoefficient φ.toRingHom
    (N.isPolynomialSequence_defect Φ χ he₀ t v hv)).trans ?_
  refine congrArg linearCoefficient (funext fun n => ?_)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [N.map_defect Φ φ _ _ v hv hv', map_pow]

include he₀ χ in
/-- The splitting function vanishes at `1`. -/
theorem split_one (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.split Φ 1 v hv = 0 := by
  have e := N.defect_eq_split Φ χ he₀ 1 1 v hv
  rw [N.defect_one_left Φ he₀, one_mul, add_sub_cancel_right] at e
  exact e.symm

end AlgebraicGeometry.SchemeTorsor.NearSection

end
