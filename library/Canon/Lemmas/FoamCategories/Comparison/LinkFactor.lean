/-
Koszul factors between two alphabets.
-/
import Canon.Lemmas.FoamCategories.Comparison.RowsMerge
import Canon.Lemmas.FoamCategories.Comparison.TotalPotential
import Canon.Lemmas.FoamCategories.Comparison.TurnPair

/-!
# Koszul factors between two alphabets

The link from `v` to `u`, two alphabets of `m` elementary symmetric functions, has the rows
`(∂_j p(u, v), u_j - v_j)` of the power sum `p`.  Arcs, vertices and the factors that kill an
alphabet are links.

* `FoamCat.ColouredKR.Factor.link`: the link.
* `FoamCat.ColouredKR.Factor.map_link`: a link over another ring.
* `FoamCat.ColouredKR.Factor.isMorphic_link`: its potential.
* `FoamCat.ColouredKR.sameTotal_equiv`: renamed bases and moved shifts of degrees.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ τ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ} {c : ℕ}

/-- The Koszul differential of a set of rows over another ring. -/
theorem mapRange_differential_single (ψ : MvPolynomial σ k →+* MvPolynomial τ k)
    (a b : Fin c → MvPolynomial σ k) (S : Finset (Fin c)) :
    (differential a b (Finsupp.single S 1)).mapRange ψ (map_zero ψ) =
      differential (ψ ∘ a) (ψ ∘ b) (Finsupp.single S 1) := by
  rw [differential, differential, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  refine (map_sum (Finsupp.mapRange.addMonoidHom ψ.toAddMonoidHom) _ _).trans ?_
  refine Finset.sum_congr rfl fun r _ => (Finsupp.mapRange_single (hf := map_zero ψ)).trans ?_
  simp [apply_ite ψ]

/-- A factor of rows over another ring. -/
theorem Factor.map_ofRows (ψ : MvPolynomial σ k →+* MvPolynomial τ k) (s : ℤ) (d : Fin c → ℤ)
    (a b : Fin c → MvPolynomial σ k) :
    (Factor.ofRows γ s d a b).map ψ = Factor.ofRows γ s d (ψ ∘ a) (ψ ∘ b) :=
  Sigma.ext rfl (heq_of_eq (funext fun S : Finset (Fin c) =>
    Prod.ext rfl (Prod.ext (mapRange_differential_single ψ a b S)
      (Finsupp.mapRange_zero (hf := map_zero ψ)))))

/-- A factor of homogeneous rows is morphic, its potential the sum of the products of the rows. -/
theorem Factor.isMorphic_ofRows {s : ℤ} {d : Fin c → ℤ} {a b : Fin c → MvPolynomial σ k}
    (ha : ∀ r, IsWeightedHomogeneous wt (a r) (2 * γ - d r))
    (hb : ∀ r, IsWeightedHomogeneous wt (b r) (d r)) :
    (Factor.ofRows γ s d a b).IsMorphic wt γ (∑ r, a r * b r) where
  sq S := by
    have e : ∀ y : Finset (Fin c) →₀ MvPolynomial σ k,
        Finsupp.linearCombination (MvPolynomial σ k)
          (fun T => differential a b (Finsupp.single T 1)) y = differential a b y := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single T q =>
        rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
          mul_one]
    refine (e (differential a b (Finsupp.single S 1))).trans ?_
    exact (linearCombination_linearCombination a b (Finsupp.single S 1)).trans
      ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single S) (mul_one _)))
  comm S := by
    have h0 : (Factor.ofRows γ s d a b).δ = fun _ => 0 := rfl
    rw [h0]
    simp [Finsupp.linearCombination_apply]
  d_mem S := by
    classical
    suffices H : ∀ S : Finset (Fin c), differential a b (Finsupp.single S 1) ∈
        gradedPiece wt (fun T : Finset (Fin c) => ((T.card : ZMod 2), (0 : ℤ))) (rowsDegree γ s d)
          ((S.card : ZMod 2) + 1, 0) (rowsDegree γ s d S + γ) from H S
    clear S
    intro S
    have e : differential a b (Finsupp.single S 1) =
        (∑ z, Sum.elim a b z • generator z) (Finsupp.single S 1) :=
      (LinearMap.congr_fun (sum_smul_generator (Sum.elim a b)) _).symm
    rw [e, LinearMap.sum_apply]
    refine sum_mem fun z _ => fun T => ?_
    obtain ⟨U, κ, hκ, hκh, hdeg⟩ := exists_generator_apply (k := k) (wt := wt) γ z T
    rw [LinearMap.smul_apply, Finsupp.smul_apply, hκ, smul_eq_mul]
    by_cases hU : U = S
    swap
    · rw [Finsupp.single_eq_of_ne hU, mul_zero, mul_zero]
      exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩
    subst hU
    rcases hdeg with rfl | ⟨-, hpar, hq⟩
    · rw [zero_mul, mul_zero]
      exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩
    refine ⟨fun hne => (hne (Prod.ext hpar rfl)).elim, ?_⟩
    rw [Finsupp.single_eq_same, mul_one]
    have hz : IsWeightedHomogeneous wt (Sum.elim a b z) (entryDegree (2 * γ) d z) :=
      Sum.rec ha hb z
    convert hz.mul hκh using 1
    rw [hq d s]
    rcases z with r | r <;> simp only [entryDegree, Sum.elim_inl, Sum.elim_inr] <;> ring
  δ_label S T hne := absurd (show ((Factor.ofRows γ s d a b).δ S) T = 0 from rfl) hne

section Link

variable (n : ℕ) (s : ℤ) {m : ℕ}

/-- The link from the alphabet `v` to the alphabet `u`, shifted by `s`. -/
def Factor.link (u v : Fin m → MvPolynomial σ k) : Factor k σ :=
  Factor.ofRows ((n : ℤ) + 1) s (fun i => 2 * (((i : ℕ) : ℤ) + 1))
    (telescopingQuotient k (powerSumInElementary k m n) u v) fun i => u i - v i

variable {n s}

/-- A link over another ring. -/
theorem Factor.map_link (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (u v : Fin m → MvPolynomial σ k) :
    (Factor.link n s u v).map ψ.toRingHom = Factor.link n s (ψ ∘ u) (ψ ∘ v) := by
  rw [Factor.link, Factor.map_ofRows, Factor.link]
  congr 1 <;> funext i
  · exact map_telescopingQuotient ψ _ u v i
  · exact map_sub ψ _ _

/-- A link is morphic, its potential the difference of the power sums. -/
theorem Factor.isMorphic_link {u v : Fin m → MvPolynomial σ k}
    (hu : ∀ i, IsWeightedHomogeneous wt (u i) (2 * (((i : ℕ) : ℤ) + 1)))
    (hv : ∀ i, IsWeightedHomogeneous wt (v i) (2 * (((i : ℕ) : ℤ) + 1))) :
    (Factor.link n s u v).IsMorphic wt ((n : ℤ) + 1)
      (aeval u (powerSumInElementary k m n) - aeval v (powerSumInElementary k m n)) := by
  rw [← sum_telescopingQuotient_mul_eq]
  exact Factor.isMorphic_ofRows (fun i => isWeightedHomogeneous_telescopingQuotient
    (isWeightedHomogeneous_powerSumInElementary k m n) hu hv i) fun i => (hu i).sub (hv i)

end Link

section Equiv

variable {m : ℕ} {F F' : Fin m → Factor k σ} (e : ∀ i, (F i).Gen ≃ (F' i).Gen) (p : Fin m → ℤ)

/-- **Renamed bases, the shifts of degrees moved between the factors, keep the homology.** -/
theorem sameTotal_equiv (hp : ∑ i, p i = 0)
    (hpar : ∀ i g, (F' i).parity (e i g) = (F i).parity g)
    (hhom : ∀ i g, (F' i).homDegree (e i g) = (F i).homDegree g)
    (hq : ∀ i g, (F' i).qDegree (e i g) = (F i).qDegree g + p i)
    (hd : ∀ i g, (F' i).d (e i g) = ((F i).d g).mapDomain (e i))
    (hδ : ∀ i g, (F' i).δ (e i g) = ((F i).δ g).mapDomain (e i)) :
    SameTotal wt wt γ F F' ∧ SameTotal wt wt γ F' F := by
  let π : Total F ≃ₗ[MvPolynomial σ k] Total F' := Finsupp.domLCongr (Equiv.piCongrRight e)
  have hslot : ∀ (g : ∀ i, (F i).Gen) (i : Fin m) (y : (F i).Gen →₀ MvPolynomial σ k),
      π (y.mapDomain (Function.update g i)) =
        (y.mapDomain (e i)).mapDomain (Function.update (fun l => e l (g l)) i) := fun g i y => by
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun u _ => funext fun l => ?_
    exact Function.apply_update (fun l => e l) g i u l
  have hπ : ∀ x g, π x (fun l => e l (g l)) = x g := fun x g => by
    change x ((Equiv.piCongrRight e).symm _) = x g
    exact congrArg x (funext fun l => (e l).symm_apply_apply (g l))
  refine sameTotal_and_symm (π.toLinearMap.restrictScalars k) (fun x => ?_)
    (fun x => ?_) (fun ε i j x hx g' => ?_) π.bijective
  · change π (totalD F x) = totalD F' (π x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      rw [show π (Finsupp.single g a) = Finsupp.single (fun l => e l (g l)) a from
        Finsupp.equivMapDomain_single _ _ _]
      simp only [totalD, Finsupp.linearCombination_single, map_smul, map_sum]
      refine congrArg (a • ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_zsmul, hslot, ← hd]
      simp only [parityBefore, hpar]
  · change π (totalDelta F x) = totalDelta F' (π x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      rw [show π (Finsupp.single g a) = Finsupp.single (fun l => e l (g l)) a from
        Finsupp.equivMapDomain_single _ _ _]
      simp only [totalDelta, Finsupp.linearCombination_single, map_smul, map_sum]
      refine congrArg (a • ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_zsmul, hslot, ← hδ]
      simp only [homDegreeBefore, hhom]
  · obtain ⟨g, rfl⟩ : ∃ g : ∀ l, (F l).Gen, (fun l => e l (g l)) = g' :=
      ⟨fun l => (e l).symm (g' l), funext fun l => (e l).apply_symm_apply (g' l)⟩
    change (_ → π x _ = 0) ∧ IsWeightedHomogeneous wt (π x _) _
    rw [hπ]
    obtain ⟨h₁, h₂⟩ := hx g
    simp only [hpar, hhom, hq, Finset.sum_add_distrib, hp, add_zero]
    exact ⟨h₁, h₂⟩

end Equiv

end FoamCat.ColouredKR
