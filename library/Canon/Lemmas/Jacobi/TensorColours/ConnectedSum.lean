/-
The weight system of a structure tensor and connected sums of chord diagrams.
-/
import Canon.Lemmas.Jacobi.TensorColours.Basic

/-!
# The weight system of a structure tensor and connected sums

The sum over the states of the products of the matrices met along a chord diagram on one circle,
cut open, commutes with the matrices.  If only scalars commute with them it is a scalar, so the
weight system turns a connected sum along a circle into a product.

## Main results

* `Jacobi.commute_sum_tensorFamily_ofFn`: the operator of a diagram on one line commutes with the
  matrices.
* `Jacobi.tensorChordWeight_connectedSum`: the weight of a connected sum.
-/

noncomputable section

namespace Jacobi

open Finset ChordDiagram

/-- Exchanging the outer indices changes the sign of a structure tensor. -/
theorem IsStructureTensor.swap13 {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    {f : ι → ι → ι → R} (hf : IsStructureTensor f) (a b c : ι) : f c b a = -f a b c := by
  rw [hf.swap12 b c a, hf.swap23 b a c, hf.swap12 a b c, neg_neg]

/-- The commutator of an element with a product, as a sum over the factors. -/
theorem prod_ofFn_mul_sub {A : Type*} [Ring A] (Z : A) :
    ∀ {n : ℕ} (g : Fin n → A), (List.ofFn g).prod * Z - Z * (List.ofFn g).prod =
      ∑ k, (List.ofFn (Function.update g k (g k * Z - Z * g k))).prod
  | 0, g => by simp
  | n + 1, g => by
    have ih := prod_ofFn_mul_sub Z (fun k => g k.succ)
    rw [Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.prod_cons, Function.update_apply, Fin.succ_ne_zero, if_false,
      (Fin.succ_ne_zero _).symm, Fin.succ_inj, if_true] at ih ⊢
    rw [← Finset.mul_sum]
    refine Eq.trans ?_ (congrArg _ (congrArg _ (ih.trans (sum_congr rfl fun j _ => ?_))))
    · noncomm_ring
    · exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => Function.update_apply ..)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [CommRing K] {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq ι] in
/-- The product of a list of matrices is linear in every place. -/
theorem prod_ofFn_update_sum_index {n : ℕ} (g : Fin n → Matrix N N K) (k : Fin n)
    (c : ι → K) (Y : ι → Matrix N N K) :
    (List.ofFn (Function.update g k (∑ e, c e • Y e))).prod =
      ∑ e, c e • (List.ofFn (Function.update g k (Y e))).prod := by
  simp only [← MultilinearMap.mkPiAlgebraFin_apply (R := K), MultilinearMap.map_update_sum,
    MultilinearMap.map_update_smul]

omit [DecidableEq ι] in
/-- The sum over the states of a pairing of the places of a line of the products of the matrices
commutes with the matrices. -/
theorem commute_sum_tensorFamily_ofFn {f : ι → ι → ι → K} (hf : IsStructureTensor f)
    {Y : ι → Matrix N N K}
    (hY : ∀ a b, ∑ e, f e b a • Y e = Y a * Y b - Y b * Y a)
    {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (g : Fin n → L) (pt : Fin n → Fin n)
    (hne : ∀ k, pt k ≠ k) (hgp : ∀ k, g (pt k) = g k)
    (honly : ∀ k k', g k' = g k → k' = k ∨ k' = pt k) (b : ι) :
    Commute (∑ σ : L → ι, (List.ofFn fun k => Y (σ (g k))).prod) (Y b) := by
  refine sub_eq_zero.1 ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  simp only [prod_ofFn_mul_sub, ← hY, prod_ofFn_update_sum_index]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hpt : ∀ k, pt (pt k) = k := fun k => by
    rcases honly (pt k) k (hgp k).symm with h | h
    · exact absurd h.symm (hne k)
    · exact h.symm
  refine Finset.sum_involution
    (fun x _ => ((Function.update x.1.1 (g x.1.2) x.2, pt x.1.2), x.1.1 (g x.1.2)))
    ?_ (fun x _ _ h => hne x.1.2 (congrArg (fun y => y.1.2) h)) (fun x _ => mem_univ _) ?_
  · rintro ⟨⟨σ, k⟩, e⟩ _
    dsimp only
    rw [hgp k, Function.update_self, hf.swap13 e b (σ (g k))]
    rw [neg_smul, add_neg_eq_zero]
    refine congrArg (_ • ·) (congrArg List.prod (congrArg List.ofFn (funext fun j => ?_)))
    rcases eq_or_ne j k with rfl | hjk
    · rw [Function.update_self, Function.update_of_ne (hne j).symm, Function.update_self]
    rw [Function.update_of_ne hjk]
    rcases eq_or_ne j (pt k) with rfl | hjp
    · rw [Function.update_self, hgp k]
    rw [Function.update_of_ne hjp,
      Function.update_of_ne fun h => (honly k j h).elim hjk hjp]
  · rintro ⟨⟨σ, k⟩, e⟩ _
    dsimp only
    rw [hgp k, Function.update_self, Function.update_idem, Function.update_eq_self, hpt]

variable {f : ι → ι → ι → K} (hf : IsStructureTensor f) {k : ℕ} {J : Fin k → Type*}
  [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) K}

omit [Fintype N] [DecidableEq N] [DecidableEq ι] [∀ s, DecidableEq (J s)] in
/-- The matrices of one circle form a family. -/
theorem IsTensorFamily.single (hX : IsTensorFamily f X) (i : Fin k) :
    IsTensorFamily f (S := Fin 1) (J := fun _ => J i) fun _ => X i :=
  fun _ => hX i

omit [Fintype N] [DecidableEq N] in
/-- If only scalars commute with the matrices of the `i`-th circle, the weight system turns a
connected sum along it into a product, up to the dimension of that representation. -/
theorem tensorChordWeight_connectedSum (hX : IsTensorFamily f X) (i : Fin k)
    (hsc : ∀ Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1)
    (a : ChordDiagram.Space K 1) (x : ChordDiagram.Space K k) :
    (Fintype.card (J i) : K) * tensorChordWeight hf hX (ChordDiagram.Space.connectedSum i a x) =
      tensorChordWeight hf (hX.single i) a * tensorChordWeight hf hX x := by
  classical
  suffices H : ∀ (u : Fin 1 → List ℕ) (hu : IsCode u) (w : Fin k → List ℕ) (hw : IsCode w),
      (Fintype.card (J i) : K) * tensorChordWeight hf hX (ChordDiagram.Space.connectedSum i
        (ChordDiagram.Space.of K (OnCircles.mk u hu))
        (ChordDiagram.Space.of K (OnCircles.mk w hw))) =
      tensorChordWeight hf (hX.single i) (ChordDiagram.Space.of K (OnCircles.mk u hu)) *
        tensorChordWeight hf hX (ChordDiagram.Space.of K (OnCircles.mk w hw)) by
    have h1 : ∀ A : OnCircles 1,
        (Fintype.card (J i) : K) • (tensorChordWeight hf hX).comp
            (ChordDiagram.Space.connectedSum i (ChordDiagram.Space.of K A)) =
          tensorChordWeight hf (hX.single i) (ChordDiagram.Space.of K A) •
            tensorChordWeight hf hX := fun A =>
      ChordDiagram.Space.hom_ext fun D => by
        obtain ⟨u, hu, rfl⟩ := A.exists_mk
        obtain ⟨w, hw, rfl⟩ := D.exists_mk
        exact H u hu w hw
    have h2 : (Fintype.card (J i) : K) •
        (tensorChordWeight hf hX).comp ((ChordDiagram.Space.connectedSum i).flip x) =
        tensorChordWeight hf hX x • tensorChordWeight hf (hX.single i) :=
      ChordDiagram.Space.hom_ext fun A => (LinearMap.congr_fun (h1 A) x).trans (mul_comm _ _)
    exact (LinearMap.congr_fun h2 a).trans (mul_comm _ _)
  intro u hu w hw
  set s₁ := (flat u).toFinset with hs₁
  set s₂ := (flat w).toFinset with hs₂
  set s := (flat (sumWords i u w)).toFinset with hs
  have hmem : ∀ {c}, ∀ a ∈ sumWords i u w c, a ∈ s := fun {c} a ha => by
    rw [hs, List.mem_toFinset, mem_flat]; exact ⟨c, ha⟩
  have hodd : ∀ a ∈ s₁, 2 * a + 1 ∈ s := fun a ha => by
    rw [hs₁, List.mem_toFinset, flat_fin_one] at ha
    exact hmem (c := i) _ (by
      simp [sumWords, spliceWords, prependAt_self, List.mem_map.2 ⟨a, ha, rfl⟩])
  have heven : ∀ a ∈ s₂, 2 * a ∈ s := fun a ha => by
    rw [hs₂, List.mem_toFinset, mem_flat] at ha
    obtain ⟨c, hc⟩ := ha
    refine hmem (c := c) _ ?_
    rcases eq_or_ne c i with rfl | hci
    · simp [sumWords, spliceWords, prependAt_self, hc]
    · simp [sumWords, spliceWords, prependAt, hci, hc]
  let Φ : s₁ ⊕ s₂ → s :=
    Sum.elim (fun a => ⟨2 * a.1 + 1, hodd _ a.2⟩) fun a => ⟨2 * a.1, heven _ a.2⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro (a | a) (b | b) h <;> have h' := congrArg Subtype.val h <;>
        simp only [Φ, Sum.elim_inl, Sum.elim_inr] at h'
      · exact congrArg _ (Subtype.ext (by omega))
      · omega
      · omega
      · exact congrArg _ (Subtype.ext (by omega))
    · rintro ⟨a, ha⟩
      rw [hs, List.mem_toFinset, mem_flat] at ha
      obtain ⟨c, hc⟩ := ha
      suffices H : ∃ q, (Φ q : ℕ) = a from H.imp fun q h => Subtype.ext h
      have hev : ∀ b ∈ w c, 2 * b = a → ∃ q, (Φ q : ℕ) = a := fun b hb h =>
        ⟨Sum.inr ⟨b, by rw [hs₂, List.mem_toFinset, mem_flat]; exact ⟨c, hb⟩⟩, h⟩
      rcases eq_or_ne c i with rfl | hci
      · rw [sumWords, spliceWords, prependAt_self, List.mem_append, List.mem_map,
          List.mem_map] at hc
        rcases hc with ⟨b, hb, rfl⟩ | ⟨b, hb, hba⟩
        · exact ⟨Sum.inl ⟨b, by rw [hs₁, List.mem_toFinset, flat_fin_one]; exact hb⟩, rfl⟩
        · exact hev b hb hba
      · rw [sumWords, spliceWords, prependAt, Function.update_of_ne hci, List.mem_map] at hc
        obtain ⟨b, hb, hba⟩ := hc
        exact hev b hb hba
  set op := ∑ σ : s₁ → ι, (stateFamily (fun _ : Fin 1 => X i) u σ 0).prod with hop
  have hget : ∀ j : Fin (u 0).length, (u 0).get j ∈ s₁ := fun j => by
    rw [hs₁, List.mem_toFinset, flat_fin_one]; exact List.get_mem _ _
  obtain ⟨r, hr⟩ : ∃ r : K, op = r • 1 := hsc op fun b => by
    let q : Fin (u 0).length → Σ c : Fin 1, Fin (u c).length := fun j => ⟨0, j⟩
    have hq : Function.Surjective q := fun y => by
      obtain ⟨c, j⟩ := y
      obtain rfl : c = 0 := Subsingleton.elim c 0
      exact ⟨j, rfl⟩
    choose back hback using hq
    have hiff := fun j => codePartner_spec hu (q j)
    have hops : op = ∑ σ : s₁ → ι,
        (List.ofFn fun j => X i (σ ⟨(u 0).get j, hget j⟩)).prod := by
      refine sum_congr rfl fun σ _ => congrArg List.prod ?_
      conv_lhs => rw [stateFamily, ← List.ofFn_get (u 0), List.map_ofFn]
      exact congrArg _ (funext fun j => dif_pos (hget j))
    rw [hops]
    refine commute_sum_tensorFamily_ofFn hf (hX i) _ (fun j => back (codePartner u (q j)))
      (fun j h => ?_) (fun j => ?_) (fun j j' h => ?_) b
    · exact ((hiff j _).1 rfl).1 ((hback _).symm.trans (congrArg q h))
    · refine Subtype.ext (((congrArg (placeLetter u) (hback _)).trans ((hiff j _).1 rfl).2))
    · rcases eq_or_ne (q j') (q j) with hjj | hjj
      · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 hjj).2)
      · refine Or.inr ?_
        have h3 := (hback (codePartner u (q j))).trans
          ((hiff j _).2 ⟨hjj, congrArg Subtype.val h⟩)
        exact (eq_of_heq (Sigma.mk.inj_iff.1 h3).2).symm
  rw [ChordDiagram.Space.connectedSum_of_mk_eq_of, tensorChordWeight_of hf hX _ hs.symm,
    tensorChordWeight_of hf (hX.single i) hu hs₁.symm, tensorChordWeight_of hf hX hw hs₂.symm]
  simp only [Fin.prod_univ_one, ← Matrix.trace_sum]
  rw [← hop, hr, Matrix.trace_smul, Matrix.trace_one,
    ← Equiv.sum_comp ((Equiv.ofBijective Φ hΦ).arrowCongr (Equiv.refl (ι))),
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type, sum_comm,
    mul_sum, mul_sum]
  refine sum_congr rfl fun σ₂ _ => ?_
  have key : ∀ (σ₁ : s₁ → ι) (c : Fin k),
      stateFamily X (sumWords i u w)
        (((Equiv.ofBijective Φ hΦ).arrowCongr (Equiv.refl (ι)))
          ((Equiv.sumArrowEquivProdArrow _ _ _).symm (σ₁, σ₂))) c =
      Function.update (fun c => stateFamily X w σ₂ c) i
        (stateFamily (fun _ : Fin 1 => X i) u σ₁ 0 ++ stateFamily X w σ₂ i) c := by
    intro σ₁ c
    have hval : ∀ y (h : (Φ y).1 ∈ s), ((Equiv.ofBijective Φ hΦ).arrowCongr (Equiv.refl (ι)))
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm (σ₁, σ₂)) ⟨(Φ y).1, h⟩ = Sum.elim σ₁ σ₂ y :=
      fun y h => by
        simp [Equiv.arrowCongr, show (Equiv.ofBijective Φ hΦ).symm ⟨(Φ y).1, h⟩ = y from
          (Equiv.ofBijective Φ hΦ).symm_apply_eq.2 rfl]
        rfl
    have hw' : ∀ c', ((w c').map fun a => 2 * a).map (fun a => if h : a ∈ s then
        X c' (((Equiv.ofBijective Φ hΦ).arrowCongr (Equiv.refl (ι)))
          ((Equiv.sumArrowEquivProdArrow _ _ _).symm (σ₁, σ₂)) ⟨a, h⟩) else 1) =
        stateFamily X w σ₂ c' := fun c' => by
      rw [List.map_map, stateFamily]
      refine List.map_congr_left fun a ha => ?_
      have ha₂ : a ∈ s₂ := by rw [hs₂, List.mem_toFinset, mem_flat]; exact ⟨c', ha⟩
      simp only [Function.comp_apply, dif_pos (heven a ha₂), dif_pos ha₂]
      exact congrArg _ (hval (Sum.inr ⟨a, ha₂⟩) (heven a ha₂))
    rcases eq_or_ne c i with rfl | hci
    · rw [Function.update_self, stateFamily, sumWords, spliceWords, prependAt_self,
        List.map_append, hw' c, List.map_map]
      refine congrArg (· ++ _) (List.map_congr_left fun a ha => ?_)
      have ha₁ : a ∈ s₁ := by rw [hs₁, List.mem_toFinset, flat_fin_one]; exact ha
      simp only [Function.comp_apply, dif_pos (hodd a ha₁), dif_pos ha₁]
      exact congrArg _ (hval (Sum.inl ⟨a, ha₁⟩) (hodd a ha₁))
    · rw [Function.update_of_ne hci, stateFamily, sumWords, spliceWords, prependAt,
        Function.update_of_ne hci, hw' c]
  simp only [Finset.prod_congr rfl fun c _ => congrArg (fun l => Matrix.trace (List.prod l))
    (key _ c)]
  rw [← Finset.prod_erase_mul univ _ (mem_univ i)]
  simp only [← Finset.prod_erase_mul univ (fun c => Matrix.trace
    (Function.update (fun c => stateFamily X w σ₂ c) i _ c).prod) (mem_univ i),
    Function.update_self, List.prod_append]
  have herase : ∀ v, ∀ c ∈ univ.erase i, Matrix.trace
      (Function.update (fun c => stateFamily X w σ₂ c) i v c).prod =
        Matrix.trace (stateFamily X w σ₂ c).prod := fun v c hc => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  simp only [fun v => Finset.prod_congr (s₁ := univ.erase i) rfl (herase v)]
  rw [← mul_sum, ← Matrix.trace_sum, ← sum_mul, ← hop, hr, Matrix.smul_mul, one_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring


end Jacobi

end
