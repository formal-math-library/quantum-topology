/-
The differentials of a tensor product of factors.
-/
import Canon.Lemmas.FoamCategories.Comparison.TotalTransport

/-!
# The differentials of a tensor product

Each factor has a potential, and the differential of its complex is a morphism.  Then the
differential of the tensor product squares to the sum of the potentials, commutes with that of
the complexes and is homogeneous.

* `FoamCat.ColouredKR.Factor.IsMorphic`: the conditions on a factor.
* `FoamCat.ColouredKR.totalD_totalDelta`: the two differentials commute.
* `FoamCat.ColouredKR.isTotalComplex_of_potential`: the tensor product.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k]

namespace Factor

/-- A factor with potential `w` whose differential has degree `γ`, and whose `δ` commutes with
it, keeps parities and raises the homological degree by one. -/
structure IsMorphic (F : Factor k σ) (wt : σ → ℤ) (γ : ℤ) (w : MvPolynomial σ k) : Prop where
  /-- The square of the differential is the potential. -/
  sq : ∀ g, Finsupp.linearCombination (MvPolynomial σ k) F.d (F.d g) = Finsupp.single g w
  /-- The two differentials commute. -/
  comm : ∀ g, Finsupp.linearCombination (MvPolynomial σ k) F.δ (F.d g) =
    Finsupp.linearCombination (MvPolynomial σ k) F.d (F.δ g)
  /-- The differential is homogeneous. -/
  d_mem : ∀ g, F.d g ∈ gradedPiece wt (fun h => (F.parity h, F.homDegree h)) F.qDegree
    (F.parity g + 1, F.homDegree g) (F.qDegree g + γ)
  /-- `δ` keeps parities and raises the homological degree. -/
  δ_label : ∀ g h, F.δ g h ≠ 0 → F.parity h = F.parity g ∧ F.homDegree h = F.homDegree g + 1

end Factor

variable {m : ℕ}

/-- Two families applied one after the other at two places. -/
theorem slot_comp {ι : Type} [DecidableEq ι] {G : ι → Type}
    (s : (∀ i, G i) → ℤ) (c : ∀ i, G i → G i →₀ MvPolynomial σ k)
    (g : ∀ i, G i) (i j : ι) (y : G i →₀ MvPolynomial σ k) :
    Finsupp.linearCombination (MvPolynomial σ k)
        (fun h => s h • (c j (h j)).mapDomain (Function.update h j))
        (y.mapDomain (Function.update g i)) =
      y.sum fun u a => a • s (Function.update g i u) •
        (c j (Function.update g i u j)).mapDomain (Function.update (Function.update g i u) j) := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
  rfl

/-- Values at two different places commute up to their signs. -/
theorem slot_comm {ι : Type} [DecidableEq ι] {G : ι → Type} (s s' : (∀ i, G i) → ℤ)
    (c c' : ∀ i, G i → G i →₀ MvPolynomial σ k) (g : ∀ i, G i) {i j : ι} (hij : i ≠ j)
    (ε : ℤ) (hs : ∀ u ∈ (c i (g i)).support, ∀ v ∈ (c' j (g j)).support,
      s g * s' (Function.update g i u) = ε * (s' g * s (Function.update g j v))) :
    Finsupp.linearCombination (MvPolynomial σ k)
        (fun h => s' h • (c' j (h j)).mapDomain (Function.update h j))
        (s g • (c i (g i)).mapDomain (Function.update g i)) =
      ε • Finsupp.linearCombination (MvPolynomial σ k)
        (fun h => s h • (c i (h i)).mapDomain (Function.update h i))
        (s' g • (c' j (g j)).mapDomain (Function.update g j)) := by
  rw [map_zsmul, map_zsmul, slot_comp, slot_comp, smul_smul]
  simp only [Finsupp.sum, Finset.smul_sum, Function.update_of_ne hij, Function.update_of_ne
    hij.symm, Finsupp.mapDomain, Finsupp.smul_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => ?_
  rw [Function.update_comm hij.symm]
  congr 1
  have h := congrArg (fun z : ℤ => (z : MvPolynomial σ k)) (hs u hu v hv)
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul] at h ⊢
  linear_combination (c i (g i) u * c' j (g j) v) * h

/-- Values one after the other at one place. -/
theorem slot_self {ι : Type} [DecidableEq ι] {G : ι → Type} (s s' : (∀ i, G i) → ℤ)
    (c c' : ∀ i, G i → G i →₀ MvPolynomial σ k) (g : ∀ i, G i) (i : ι)
    (hs : ∀ u ∈ (c i (g i)).support, s' (Function.update g i u) = s' g) :
    Finsupp.linearCombination (MvPolynomial σ k)
        (fun h => s' h • (c' i (h i)).mapDomain (Function.update h i))
        (s g • (c i (g i)).mapDomain (Function.update g i)) =
      (s g * s' g) • (Finsupp.linearCombination (MvPolynomial σ k) (c' i)
        (c i (g i))).mapDomain (Function.update g i) := by
  rw [map_zsmul, slot_comp, mul_smul]
  refine congrArg (s g • ·) ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finsupp.mapDomain_finsetSum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hs u hu, Function.update_self, Finsupp.mapDomain_smul, smul_comm,
    show Function.update (Function.update g i u) i = Function.update g i from
      funext fun v => Function.update_idem ..]

variable {F : Fin m → Factor k σ} {wt : σ → ℤ} {γ : ℤ} {w : Fin m → MvPolynomial σ k}

/-- A sum over the places after changing one of them. -/
theorem sum_update {G : Fin m → Type} {A : Type*} [AddCommGroup A] (f : ∀ i, G i → A)
    (g : ∀ i, G i) (i : Fin m) (u : G i) (S : Finset (Fin m)) :
    ∑ l ∈ S, f l (Function.update g i u l) =
      ∑ l ∈ S, f l (g l) + if i ∈ S then f i u - f i (g i) else 0 := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, ← Finset.sum_ite_eq' S i fun _ =>
    f i u - f i (g i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp
  · simp [h]

/-- Over a change of parity by one the sign changes, over no change it stays. -/
theorem negOnePow_parity_add (p q : ZMod 2) (n : ℤ) :
    ((n + ((q.val : ℤ) - p.val)).negOnePow : ℤ) =
      (if q = p then 1 else -1) * (n.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul, mul_comm]
  fin_cases p <;> fin_cases q <;> rfl

/-- The signs before a place after a step of the differential of a factor. -/
theorem negOnePow_before_update_d (hF : ∀ i, (F i).IsMorphic wt γ (w i)) (g : ∀ i, (F i).Gen)
    (i j : Fin m) {u : (F i).Gen} (hu : u ∈ ((F i).d (g i)).support) :
    ((parityBefore F (Function.update g i u) j).negOnePow : ℤ) =
        (if i < j then -1 else 1) * ((parityBefore F g j).negOnePow : ℤ) ∧
      homDegreeBefore F (Function.update g i u) j = homDegreeBefore F g j := by
  obtain ⟨hp, hh⟩ : (F i).parity u = (F i).parity (g i) + 1 ∧
      (F i).homDegree u = (F i).homDegree (g i) := by
    simpa using not_imp_comm.1 ((hF i).d_mem (g i) u).1 (Finsupp.mem_support_iff.1 hu)
  constructor
  · simp only [parityBefore, sum_update (fun l x => (((F l).parity x).val : ℤ)) g i u,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · rw [negOnePow_parity_add, if_neg (by rw [hp]; simp)]
    · simp
  · simp only [homDegreeBefore, sum_update (fun l x => (F l).homDegree x) g i u, hh, sub_self,
      ite_self, add_zero]

/-- The differential of a tensor product place by place. -/
theorem totalD_eq_sum : totalD F = ∑ i, Finsupp.linearCombination (MvPolynomial σ k)
    fun h => ((parityBefore F h i).negOnePow : ℤ) •
      ((F i).d (h i)).mapDomain (Function.update h i) :=
  Finsupp.lhom_ext fun g p => by
    simp only [totalD, LinearMap.sum_apply, Finsupp.linearCombination_single, Finset.smul_sum]

/-- **The two differentials of a tensor product commute.** -/
theorem totalD_totalDelta (hF : ∀ i, (F i).IsMorphic wt γ (w i)) :
    totalD F ∘ₗ totalDelta F = totalDelta F ∘ₗ totalD F := by
  classical
  set c : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k := fun i => (F i).d
  set e : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k := fun i => (F i).δ
  set s : Fin m → (∀ i, (F i).Gen) → ℤ := fun i g => ((parityBefore F g i).negOnePow : ℤ) with hs
  set s' : Fin m → (∀ i, (F i).Gen) → ℤ := fun i g => ((homDegreeBefore F g i).negOnePow : ℤ)
  have heupd : ∀ (g : ∀ i, (F i).Gen) i j, ∀ u ∈ (e i (g i)).support,
      s j (Function.update g i u) = s j g := by
    intro g i j u hu
    obtain ⟨hp, -⟩ := (hF i).δ_label (g i) u (Finsupp.mem_support_iff.1 hu)
    simp only [hs, parityBefore, sum_update (fun l x => (((F l).parity x).val : ℤ)) g i u, hp,
      sub_self, ite_self, add_zero]
  have hd : ∀ (g : ∀ i, (F i).Gen) i j, ∀ u ∈ (c i (g i)).support,
      s' j (Function.update g i u) = s' j g := fun g i j u hu =>
    congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (negOnePow_before_update_d hF g i j hu).2
  set T : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun i =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => s i h • (c i (h i)).mapDomain (Function.update h i)
  set U : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun i =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => s' i h • (e i (h i)).mapDomain (Function.update h i)
  have hD : totalD F = ∑ i, T i := totalD_eq_sum
  have hΔ : totalDelta F = ∑ i, U i := Finsupp.lhom_ext fun g p => by
    simp only [totalDelta, U, LinearMap.sum_apply, Finsupp.linearCombination_single,
      Finset.smul_sum]
    rfl
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hD, hΔ, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [T, U, Finsupp.linearCombination_single, one_smul]
  by_cases hij : i = j
  · subst hij
    rw [show T i (s' i g • _) = _ from slot_self (s' i) (s i) e c g i fun u hu => heupd g i i u hu,
      show U i (s i g • _) = _ from slot_self (s i) (s' i) c e g i fun u hu => hd g i i u hu,
      mul_comm, (hF i).comm]
  · rw [show T i (s' j g • _) = _ from
      slot_comm (s' j) (s i) e c g (Ne.symm hij) 1 fun u hu v hv => by
        rw [heupd g j i u hu, hd g i j v hv]
        ring, one_smul]

/-- **The differentials of a tensor product**: the square of the first is the sum of the
potentials, the two commute, and the first is homogeneous. -/
theorem isTotalComplex_of_potential (hF : ∀ i, (F i).IsMorphic wt γ (w i)) (hw : ∑ i, w i = 0) :
    IsTotalComplex F wt γ := by
  classical
  set c : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k := fun i => (F i).d
  set s : Fin m → (∀ i, (F i).Gen) → ℤ := fun i g => ((parityBefore F g i).negOnePow : ℤ) with hs
  have hpar : ∀ (g : ∀ i, (F i).Gen) i, ∀ u ∈ (c i (g i)).support,
      (F i).parity u = (F i).parity (g i) + 1 ∧ (F i).homDegree u = (F i).homDegree (g i) := by
    intro g i u hu
    simpa using not_imp_comm.1 ((hF i).d_mem (g i) u).1 (Finsupp.mem_support_iff.1 hu)
  have hsupd : ∀ (g : ∀ i, (F i).Gen) i j, ∀ u ∈ (c i (g i)).support,
      s j (Function.update g i u) = (if i < j then -1 else 1) * s j g := fun g i j _ hu =>
    (negOnePow_before_update_d hF g i j hu).1
  have hsq : ∀ i g, s i g * s i g = 1 := fun i g => by
    simp only [hs, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  set T : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun i =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => s i h • (c i (h i)).mapDomain (Function.update h i)
  have hD : totalD F = ∑ i, T i := totalD_eq_sum
  have hT : ∀ i g, T i (Finsupp.single g 1) =
      s i g • (c i (g i)).mapDomain (Function.update g i) := fun i g => by
    simp only [T, Finsupp.linearCombination_single, one_smul]
  have hanti : ∀ g i j, i ≠ j →
      T j (T i (Finsupp.single g 1)) + T i (T j (Finsupp.single g 1)) = 0 := fun g i j hij => by
    rw [hT, hT, show T j (s i g • _) = _ from
        slot_comm (s i) (s j) c c g hij (-1) fun u hu v hv => ?_,
      neg_one_smul, neg_add_cancel]
    rw [hsupd g i j u hu, hsupd g j i v hv]
    rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt] <;> ring
  have hdiag : ∀ g i, T i (T i (Finsupp.single g 1)) = Finsupp.single g (w i) := fun g i => by
    rw [hT, show T i (s i g • _) = _ from slot_self (s i) (s i) c c g i
      fun u hu => by rw [hsupd g i i u hu, if_neg (lt_irrefl i), one_mul],
      hsq, one_smul, (hF i).sq, Finsupp.mapDomain_single, Function.update_eq_self]
  refine ⟨fun x => ?_, fun x hx => ?_, fun ε i j x hx => ?_⟩
  · have h0 : totalD F ∘ₗ totalD F = 0 := by
      refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, hD,
        LinearMap.sum_apply, map_sum]
      rw [← Finset.sum_product' (f := fun i j => T j (T i (Finsupp.single g 1))),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ) fun p => p.1 = p.2,
        Finset.sum_involution
          (s := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m => ¬p.1 = p.2)
          (f := fun p => T p.2 (T p.1 (Finsupp.single g 1))) (fun p _ => p.swap)
          (fun p hp => hanti g _ _ (Finset.mem_filter.1 hp).2)
          (fun p hp _ h => (Finset.mem_filter.1 hp).2 (congrArg Prod.snd h))
          (fun p hp => by simpa [eq_comm] using (Finset.mem_filter.1 hp).2) (fun _ _ => rfl),
        add_zero, Finset.sum_bij' (t := Finset.univ) (g := fun i => Finsupp.single g (w i))
          (fun p _ => p.1) (fun i _ => (i, i)) (fun p _ => Finset.mem_univ _)
          (fun i _ => by simp) (fun p hp => Prod.ext rfl (by simpa using hp)) (fun _ _ => rfl)
          fun p hp => by rw [show p.2 = p.1 by simpa [eq_comm] using hp, hdiag]]
      rw [← Finsupp.single_finsetSum, hw, Finsupp.single_zero]
    exact LinearMap.congr_fun h0 x
  · calc totalD F (totalDelta F x) = totalDelta F (totalD F x) :=
          LinearMap.congr_fun (totalD_totalDelta hF) x
      _ = 0 := by rw [hx, map_zero]
  · rw [totalPiece_eq] at hx ⊢
    refine map_mem_gradedPiece (f := fun a : ZMod 2 × ℤ => (a.1 + 1, a.2)) (γ := γ)
      (φ := RingHom.id _) (fun _ _ h => h) (fun g => ?_) hx
    rw [hD, LinearMap.sum_apply]
    refine sum_mem fun l _ => ?_
    rw [hT]
    refine zsmul_mem ?_ _
    rw [← Finsupp.sum_single (c l (g l)), Finsupp.sum, Finsupp.mapDomain_finsetSum]
    refine sum_mem fun u hu => ?_
    obtain ⟨hp, hh⟩ := hpar g l u hu
    rw [Finsupp.mapDomain_single, ← mul_one (c l (g l) u), ← smul_eq_mul, ← Finsupp.smul_single,
      show ((totalLabel F g).1 + 1, (totalLabel F g).2) = totalLabel F (Function.update g l u) by
        simp only [totalLabel, sum_update (fun l x => (F l).parity x) g l u,
          sum_update (fun l x => (F l).homDegree x) g l u, Finset.mem_univ, if_true, hp, hh,
          sub_self, add_zero, add_sub_cancel_left],
      show totalDegree F g + γ = ((F l).qDegree (g l) + γ - (F l).qDegree u) +
          totalDegree F (Function.update g l u) by
        simp only [totalDegree, sum_update (fun l x => (F l).qDegree x) g l u, Finset.mem_univ,
          if_true]
        ring]
    exact smul_mem_gradedPiece ((hF l).d_mem (g l) u).2 (single_one_mem_gradedPiece _)

end FoamCat.ColouredKR
