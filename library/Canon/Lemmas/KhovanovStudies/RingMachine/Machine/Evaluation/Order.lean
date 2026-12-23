/-
The lasagna machine over a commutative ring: order (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Order
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Order

/-!
# Over a commutative ring: order

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Order`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.fold_reindex`: composites along renumbered schedules agree.
* `CappedSystem.value_reindex`: **The values of a renumbered system are those of the system times
  the Koszul sign.**
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {ι ι' : Type}

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq ι] [DecidableEq ι']

variable (Y : CappedSystem P ι') (e : ι ≃ ι') {p : P} {a : ι' → ℝ}

variable [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)

/-- Composites along renumbered schedules agree. -/
theorem fold_reindex (ha : ∀ j, (p, a j) ∈ (Y.sect j).dom) {d : ι' → ℤ}
    (w : ∀ j, A.space (Y.sectLink (ha j)) (d j)) : ∀ {J : Finset ι} {K : Finset ι'}
    (hK : J.map e.toEmbedding = K) {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : (Y.reindex e).IsSchedule p (fun i => a (e i)) J t l τ)
    (hs' : Y.IsSchedule p a K t (l.map e) τ)
    {n m : ℤ} (h : n + (l.map fun i => d (e i)).sum = m) (h' : n + ((l.map e).map d).sum = m)
    (x : A.space ((Y.reindex e).link hs.start) n),
    CappedSystem.fold Y B ha w K t (l.map e) τ hs' h'
        (CappedSystem.linkCast Y A hK ((isLevel_reindex Y e).1 hs.start) hs'.start n x) =
      CappedSystem.fold (Y.reindex e) B (fun i => ha (e i)) (fun i => w (e i)) J t l τ hs h x
  | J, K, hK, t, [], τ, hs, hs', n, m, h, h', x => by
    subst hK
    obtain rfl : J = ∅ := hs.1
    rfl
  | J, K, hK, t, i :: l, τ, hs, hs', n, m, h, h', x => by
    subst hK
    simp only [fold, LinearMap.comp_apply]
    refine Eq.trans ?_ (fold_reindex ha w (Finset.map_erase e.toEmbedding J i) hs.2.2.2.2.2
      hs'.2.2.2.2.2 (n := n + d (e i)) (m := m) (by simpa [add_assoc] using h)
      (by simpa [add_assoc] using h') _)
    refine congrArg (CappedSystem.fold Y B ha w _ (a (e i)) (l.map e) τ hs'.2.2.2.2.2 (n := n + d
        (e i))
      (m := m) _) ?_
    exact (CappedSystem.linkCast_relabel Y (Finset.map_erase e.toEmbedding J i) _ _ _ _ _ _ _
        _).symm

variable [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {τ : ℝ}

/-- **The values of a renumbered system are those of the system times the Koszul sign.** -/
theorem value_reindex (D : ι → ℤ × ℤ) {d : ι' → ℤ} (hD : ∀ i, (D i).1 = d (e i))
    (hτ : (Y.reindex e).IsLevel ∅ (p, τ)) (hτ' : Y.IsLevel ∅ (p, τ))
    (ha : ∀ j, (p, a j) ∈ (Y.sect j).dom) {m : ℤ} (h : ∑ i, d (e i) = m)
    (h' : ∑ j, d j = m)
    (w : ∀ j, A.space (Y.sectLink (ha j)) (d j)) :
    CappedSystem.value (Y.reindex e) B (a := fun i => a (e i)) (fun i => ha (e i)) hτ orderRank h
        (fun i => w (e i)) =
      (koszulSign e D : ℤ) • CappedSystem.value Y B ha hτ' orderRank h' w := by
  obtain ⟨a', t, l', ha', hrun⟩ := Y.exists_run hτ'
  obtain ⟨l, rfl⟩ : ∃ l : List ι, l' = l.map e :=
    ⟨l'.map e.symm, by simp [List.map_map, Function.comp_def]⟩
  have hu : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := Finset.map_univ_equiv e
  have hrun' : (Y.reindex e).IsRun p τ (fun i => a' (e i)) t l := by
    refine ⟨(isSchedule_reindex Y e).2 (hu.symm ▸ hrun.1), fun s hs x hx => hrun.2 s hs x ?_⟩
    rw [← hu]
    exact hx
  rw [CappedSystem.value_eq (Y.reindex e) B _ hτ orderRank_injective h (fun i => ha' (e i)) hrun',
    CappedSystem.value_eq Y B ha hτ' orderRank_injective h' ha' hrun]
  have hd : d = fun j => (D (e.symm j)).1 := funext fun j => by simp [hD]
  have hs := negOnePow_koszulExp_map (k := k) e D hrun'.1.nodup
    fun i => (hrun'.1.mem_iff i).2 (Finset.mem_univ i)
  rw [← hd, show (fun i => (D i).1) = fun i => d (e i) from funext hD] at hs
  simp only [runValue, MultilinearMap.coe_mk]
  rw [← Int.cast_smul_eq_zsmul k, smul_smul, hs, ← mul_assoc, ← Int.cast_mul,
    koszulSign_mul_self, Int.cast_one, one_mul]
  congr 1
  have key := fold_reindex Y e B ha' (fun j => CappedSystem.sectMove Y A (ha j) (ha' j) (d j) (w j))
      hu
    hrun'.1 hrun.1 (sum_run _ hrun'.1.nodup hrun'.1.toFinset_eq.2 h)
    (sum_run d hrun.1.nodup hrun.1.toFinset_eq.2 h') (B.one _ hrun'.link_fst_eq_zero)
  refine key.symm.trans (congrArg _ ?_)
  have : ∀ {K : Finset ι'} (hK : (Finset.univ : Finset ι).map e.toEmbedding = K)
      (h₁ : Y.IsLevel _ (p, t)) (h₂ : Y.IsLevel K (p, t)) (z₁ : (Y.link h₁).1 = 0)
      (z₂ : (Y.link h₂).1 = 0),
      CappedSystem.linkCast Y A hK h₁ h₂ 0 (B.one _ z₁) = B.one _ z₂ := by
    intro K hK h₁ h₂ z₁ z₂
    subst hK
    rfl
  exact this hu _ _ _ _

end CappedSystem

end KhovanovStudies.RingMachine

end
