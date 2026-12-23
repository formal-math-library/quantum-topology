import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.ConnectionFirstOrder

/-!
# The transport of the formal section of a connection to first order

To a point close to `a` modulo an ideal of square zero with first order coordinates `c j` the
formal section of derivatives transports a point `p` over `(a, v)` to the point with the values
`p^* s + ∑ c j p^* (∇_j s)`.

## Main definitions

* `LanglandsSpectral.specCoefficient`: an element of an algebra as a function on an open of its
  spectrum.
* `LanglandsSpectral.TangentFrame.combination`: the point with given first order coordinates.

## Main results

* `LanglandsSpectral.TangentFrame.exists_eq_combination`: points that are `1` modulo an ideal of
  square zero are combinations of the tangent vectors.
* `LanglandsSpectral.IsConnectionSection.lineValue_transportPoint`: the values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry DeRhamCrystal AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open SchemeTorsor (lineValue)

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {B : Type u} [CommRing B] [Algebra k B] {χ : UnitChart A B}

section Scaled

variable {n : ℕ} (G : TangentFrame χ n) {T : Type u} [CommRing T] [Algebra k T]

/-- An element of square zero as a map from the dual numbers. -/
abbrev scaleEps (x : T) (hx : x * x = 0) : k[ε] →ₐ[k] T :=
  DualNumber.lift ⟨(Algebra.ofId k T, x), hx, fun _ => Commute.all _ _⟩

/-- An element of square zero as a map from the dual numbers over the algebra. -/
abbrev scaleEval (x : T) (hx : x * x = 0) : T[ε] →ₐ[k] T :=
  DualNumber.lift ⟨(AlgHom.id k T, x), hx, fun _ => Commute.all _ _⟩

namespace TangentFrame

variable [IsCommMonObj A]

/-- The point with first order coordinates `c`. -/
def combination (c : Fin n → T) (hc : ∀ i, c i * c i = 0) (s : Finset (Fin n)) : closeUnit A T :=
  ∏ i ∈ s, pullClose (scaleEval (c i) (hc i)) (G.point T i)

/-- **Points that are `1` modulo an ideal of square zero are combinations of the tangent
vectors.** -/
theorem exists_eq_combination [CharZero k] [IsNoetherianRing B] {J : Ideal T} (hJ : J * J = ⊥)
    (t : closeUnit A T) (ht : t.1 ∈ congruenceUnit A J) :
    ∃ (c : Fin n → T) (hc : ∀ i, c i * c i = 0), (∀ i, c i ∈ J) ∧
      t = G.combination c hc Finset.univ := by
  let := ratAlgebraOfField k T
  let := ratAlgebraOfField k T[ε]
  let f := χ.coord t.1 (isClose_closeUnit t)
  let c := fun j => f (G.coordinate j)
  have hcJ : ∀ j, c j ∈ J := fun j => χ.coord_mem _ ht (G.unit_coordinate j)
  have hc : ∀ i, c i * c i = 0 := fun i =>
    Ideal.mem_bot.1 (hJ ▸ Ideal.mul_mem_mul (hcJ i) (hcJ i))
  refine ⟨c, hc, hcJ, ?_⟩
  let u := G.combination c hc Finset.univ
  have hpt : ∀ i, (pullClose (scaleEval (c i) (hc i)) (G.point T i)).1 ∈ congruenceUnit A J := by
    intro i
    have h := χ.mem_congruenceUnit_of_coord (I := J)
      (f := (scaleEval (c i) (hc i)).comp (G.hom i T)) fun b hb => by
        rw [AlgHom.comp_apply, DualNumber.lift_apply_apply, G.fst_hom, hb]
        simpa using Ideal.mul_mem_left J _ (hcJ i)
    rw [algHomEquivSpec_comp_assoc] at h
    exact h
  have hu : u.1 ∈ congruenceUnit A J := by
    change (((∏ i, pullClose (scaleEval (c i) (hc i)) (G.point T i)) : closeUnit A T) :
      (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) ∈ _
    rw [Submonoid.coe_finsetProd]
    exact prod_mem fun i _ => hpt i
  have hlin : ∀ j, χ.coord u.1 (isClose_closeUnit u) (G.coordinate j) = c j := fun j => by
    rw [← χ.linearPart_eq_coord (G.unit_coordinate j) u hJ hu]
    have hsum : ∀ S : Finset (Fin n), χ.linearPart (G.coordinate j) (G.combination c hc S) =
        ∑ i ∈ S, χ.linearPart (G.coordinate j)
          (pullClose (scaleEval (c i) (hc i)) (G.point T i)) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [combination, χ.linearPart_one (G.unit_coordinate j)]
      | insert i S hi ih =>
        rw [combination, Finset.prod_insert hi, χ.linearPart_mul (G.unit_coordinate j),
          Finset.sum_insert hi]
        exact congrArg (_ + ·) ih
    rw [hsum]
    simp only [← χ.map_linearPart _ (G.unit_coordinate j), G.linearPart_point, apply_ite,
      map_zero]
    simp
  have key : ∀ (g : B →ₐ[k] T), (∀ z, χ.unit z = 0 → g z ∈ J) → ∀ b,
      g b = algebraMap k T (χ.unit b) + ∑ j, TrivSqZeroExt.snd (G.tangent j b) • g
          (G.coordinate j) :=
    fun g hg b => by
    have hle : RingHom.ker χ.unit ^ 2 ≤ Ideal.comap g (⊥ : Ideal T) := by
      rw [pow_two, Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_comap, map_mul, ← hJ]
      exact Ideal.mul_mem_mul (hg x hx) (hg y hy)
    have h0 := Ideal.mem_bot.1 (hle (G.sub_mem b))
    simp only [map_sub, map_sum, map_smul, AlgHom.commutes] at h0
    linear_combination h0
  refine Subtype.ext ((χ.coord_map t.1 (isClose_closeUnit t)).symm.trans (Eq.trans ?_
    (χ.coord_map u.1 (isClose_closeUnit u))))
  refine congrArg (algHomEquivSpec · ≫ χ.map) (AlgHom.ext fun b => ?_)
  rw [key f (fun z hz => χ.coord_mem _ ht hz), key _ (fun z hz => χ.coord_mem _ hu hz)]
  simp only [hlin, c]

end TangentFrame

end Scaled

/-- An element of an algebra as a function on an open of its spectrum. -/
abbrev specCoefficient {T : Type u} [CommRing T] [Algebra k T]
    (W : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) (x : T) :
    Γ(((Spec (.of T)).asOver (Spec (.of k))).left, W) :=
  (((Spec (.of T)).asOver (Spec (.of k))).left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of T)).inv x)

/-- It is multiplicative. -/
theorem specCoefficient_mul {T : Type u} [CommRing T] [Algebra k T]
    (W : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) (x y : T) :
    specCoefficient (k := k) W (x * y) =
      specCoefficient (k := k) W x * specCoefficient (k := k) W y :=
  (congrArg _ (map_mul (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom x y)).trans (map_mul _ _ _)

variable {F : InvariantFrame A} {G : TangentFrame χ F.rank}
  (hG : ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = (F.tangent i).1)
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {a : FrameDerivative F E.characterLine}
  {e₀ : V ⟶ E.tot} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) {Φ : E.Addition e₀}
  [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A]
  {S : Φ.FormalSection} (hS : IsConnectionSection G a S)

include hG he₀ hS in
/-- **The values of the transport along a combination of tangent vectors.** -/
theorem IsConnectionSection.lineValue_transportPoint {T : Type u} [CommRing T] [Algebra k T]
    (c : Fin F.rank → T) (hc : ∀ i j, c i * c j = 0) (R : Finset (Fin F.rank))
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b = lift ((p ≫ E.proj ≫ fst A V) * (G.combination c (fun i => hc i i) R).1)
      (p ≫ E.proj ≫ snd A V))
    (h : IsCloseFst T (p ≫ E.proj) b) :
    (∀ U, b.left ⁻¹ᵁ U = (p ≫ E.proj).left ⁻¹ᵁ U) ∧
      ∀ {U : (A ⊗ V).left.Opens} {W} (hW : W ≤ (p ≫ E.proj).left ⁻¹ᵁ U) (hW')
        (s : Γ(E.characterLine, U)),
        lineValue (S.transportPoint p b h) (W := W) hW' s =
          lineValue p hW s + ∑ j ∈ R, specCoefficient W (c j) * lineValue p hW (a.op j U s) := by
  induction R using Finset.induction_on generalizing b with
  | empty =>
    have e : b = p ≫ E.proj := by
      rw [hb]
      apply CartesianMonoidalCategory.hom_ext <;> simp [TangentFrame.combination]
    subst e
    refine ⟨fun U => rfl, fun {U W} hW hW' s => ?_⟩
    rw [Finset.sum_empty, add_zero,
      SchemeTorsor.lineValue_congr (S.transportPoint_self he₀ p h) hW' s]
  | insert i R hi ih =>
    let t := G.combination c (fun i => hc i i) R
    let b' := lift ((p ≫ E.proj ≫ fst A V) * t.1) (p ≫ E.proj ≫ snd A V)
    have h' : IsCloseFst T (p ≫ E.proj) b' := by
      refine ⟨?_, by simp [b']⟩
      rw [lift_fst, Category.assoc]
      have := (IsClose.refl (p ≫ E.proj ≫ fst A V)).mul (isClose_closeUnit t)
      rw [mul_one] at this
      exact this.symm
    obtain ⟨hpre, hval⟩ := ih b' rfl h'
    let q := S.transportPoint p b' h'
    have hq : q ≫ E.proj = b' := S.transportPoint_proj p b' h'
    let ψ := scaleEps (k := k) (c i) (hc i i)
    have hψ : ψ ε = c i := by simp [ψ]
    have hbt : b = tangentTranslate (dualPoint ψ) (F.tangent i) (q ≫ E.proj) := by
      rw [hb, hq, tangentTranslate, lift_fst, lift_snd, TangentFrame.combination,
        Finset.prod_insert hi, Submonoid.coe_mul]
      congr 1
      rw [mul_comm (pullClose _ _).1, ← mul_assoc]
      congr 1
      change algHomEquivSpec _ ≫ (G.point T i).1 = _
      rw [point_eq_dualPoint G hG, ← algHomEquivSpec_comp_assoc]
      congr 2
      exact DualNumber.algHom_ext (by simp [ψ, dualNumberMap])
    subst hbt
    have h₂ : IsCloseFst T (q ≫ E.proj)
        (tangentTranslate (dualPoint ψ) (F.tangent i) (q ≫ E.proj)) :=
      (hq.symm ▸ h'.symm).trans h
    have hm := hS.isMovedPoint_transportPoint hG he₀ i ψ q h₂
    have htr := S.transportPoint_trans he₀ p b' _ h' h₂ h
    refine ⟨fun U => by rw [preimage_tangentTranslate, hq, hpre], fun {U W} hW hW' s => ?_⟩
    have hWq : W ≤ (q ≫ E.proj).left ⁻¹ᵁ U := by rw [hq, hpre]; exact hW
    rw [SchemeTorsor.lineValue_congr htr.symm hW' s, hm.value hWq,
      movedValue_apply, hval hW hWq s, hval hW hWq (a.op i U s), Finset.sum_insert hi,
      epsOn, epsSection_dualPoint, hψ, mul_add, Finset.mul_sum, Finset.sum_eq_zero
        (f := fun j => specCoefficient W (c i) * (specCoefficient W (c j) *
          lineValue p hW (a.op j U (a.op i U s)))) fun j _ => by
          rw [← mul_assoc, ← specCoefficient_mul, hc i j, specCoefficient, map_zero, map_zero,
            zero_mul]]
    abel

end LanglandsSpectral

end
