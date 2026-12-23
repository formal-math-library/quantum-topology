/-
Lemmas only: the top degree of a complex over a polynomial ring and of its hat complex.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.HatPart
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The top degree when the variables are set to zero

A free complex over `F₂[U_1, …, U_l]` whose variables have degree `-2` has its top class in degree
zero: some cycle of degree zero is no boundary, and every cycle of positive degree is a boundary.
Setting one variable after the other to zero keeps this, by the exact sequence of a variable.  So
the hat complex, with all variables zero, has its top class in degree zero as well.

## Main results

* `FurtherNotions.LinkKnotFloer.isGreatest_classDegrees_of_minus`.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Link FloerAnalysis.MinusLaws Finsupp

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- Modulo the subgroup `I` the complex has its top class in degree zero. -/
def HasTopModulo {V : Type*} [AddCommGroup V] (grade : ℤ → AddSubgroup V) (d : V →+ V)
    (I : AddSubgroup V) : Prop :=
  (∀ e, 0 < e → ∀ c ∈ grade e, d c ∈ I → ∃ a ∈ grade (e + 1), c - d a ∈ I) ∧
    ∃ c ∈ grade 0, d c ∈ I ∧ ∀ a ∈ grade 1, c - d a ∉ I

/-- **One variable set to zero**: the top class stays in degree zero. -/
theorem HasTopModulo.step {V : Type*} [AddCommGroup V] {grade : ℤ → AddSubgroup V} {d U : V →+ V}
    {I I' : AddSubgroup V} (h : HasTopModulo grade d I)
    (hd : ∀ e, ∀ c ∈ grade e, d c ∈ grade (e - 1))
    (hU : ∀ e, ∀ c ∈ grade e, U c ∈ grade (e - 2)) (hdd : ∀ c, d (d c) = 0)
    (hdU : ∀ c, d (U c) = U (d c)) (hdI : ∀ c ∈ I, d c ∈ I) (hUI : ∀ c ∈ I, U c ∈ I)
    (hinj : ∀ c, U c ∈ I → c ∈ I) (hII' : I ≤ I') (hUI' : ∀ c, U c ∈ I')
    (hI' : ∀ e, ∀ c ∈ grade e, c ∈ I' → ∃ b ∈ grade (e + 2), c - U b ∈ I) :
    HasTopModulo grade d I' := by
  have at' : ∀ {i j : ℤ} {c : V}, c ∈ grade i → i = j → c ∈ grade j := fun h e => e ▸ h
  -- a multiplier `b` of the variable in a cycle modulo `I'` is a cycle modulo `I`
  have key : ∀ c b, d c - U b ∈ I → d b ∈ I := fun c b h => hinj _ <| by
    have := hdI _ h
    rw [map_sub, hdd, zero_sub, hdU] at this
    exact (AddSubgroup.neg_mem_iff I).1 this
  obtain ⟨hpos, c₀, hc₀, hdc₀, hne⟩ := h
  refine ⟨fun e he c hc hdc => ?_, c₀, hc₀, hII' hdc₀, fun a ha hmem => ?_⟩
  · obtain ⟨b, hb, hcb⟩ := hI' _ _ (hd e c hc) hdc
    obtain ⟨a, ha, hba⟩ := hpos (e + 1) (by omega) b (at' hb (by ring)) (key c b hcb)
    obtain ⟨a', ha', h'⟩ := hpos e he (c - U a) (sub_mem hc (at' (hU _ a ha) (by ring))) (by
      rw [map_sub, hdU, show d c - U (d a) = d c - U b + U (b - d a) by rw [map_sub]; abel]
      exact add_mem hcb (hUI _ hba))
    refine ⟨a', ha', ?_⟩
    rw [show c - d a' = c - U a - d a' + U a by abel]
    exact add_mem (hII' h') (hUI' a)
  · obtain ⟨b, hb, hcb⟩ := hI' 0 _ (sub_mem hc₀ (at' (hd 1 a ha) (by ring))) hmem
    have hdb : d b ∈ I := hinj _ <| by
      have := sub_mem hdc₀ (hdI _ hcb)
      rw [map_sub, map_sub, hdd, sub_zero, hdU] at this
      rwa [sub_sub_cancel] at this
    obtain ⟨a', ha', hba⟩ := hpos 2 two_pos b (at' hb (by ring)) hdb
    refine hne (a + U a') (add_mem ha (at' (hU _ a' ha') (by ring))) ?_
    rw [map_add, hdU, show c₀ - (d a + U (d a')) = c₀ - d a - U b + U (b - d a') by
      rw [map_sub]; abel]
    exact add_mem hcb (hUI _ hba)

variable {Γ : Type*} {l : ℕ} {M : Γ → ℤ} {A : Γ → Fin l → ℚ}
  {d : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin l) (ZMod 2))}

/-- **Some variables set to zero.**  A filtered complex with its top class in degree zero keeps this
modulo the monomials that contain one of the given variables. -/
theorem hasTopModulo_monomialSpan
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) d)
    (h₀ : ∃ c ∈ maslovPiece M 0, d c = 0 ∧ c ∉ LinearMap.range d)
    (hpos : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, d c = 0 → c ∈ LinearMap.range d)
    (S : Finset (Fin l)) :
    HasTopModulo (maslovPiece M) d.toAddMonoidHom
      (monomialSpan fun _ m => ∃ i ∈ S, m i ≠ 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero : ∀ c, c ∈ monomialSpan (G := Γ) (fun _ m => ∃ i ∈ (∅ : Finset (Fin l)), m i ≠ 0) ↔
        c = 0 := fun c => by
      refine ⟨fun hc => Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_, ?_⟩
      · by_contra hne
        obtain ⟨i, hi, -⟩ := hc x m (by simpa using hne)
        exact absurd hi (Finset.notMem_empty i)
      · rintro rfl
        exact zero_mem _
    refine ⟨fun e he c hc hdc => ?_, ?_⟩
    · -- the part of degree `e + 1` of a chain with boundary `c`
      obtain ⟨a, rfl⟩ := hpos e he c hc ((hzero _).1 hdc)
      obtain ⟨s, hs⟩ := h.exists_level_eq_top
      obtain ⟨a₀, -, ha₀, r, -, hr, rfl⟩ := h.exists_add_of_mem_level (s := s) (c := a)
        (by rw [hs s le_rfl]; trivial) (e + 1)
      have hda₀ := h.d_mem_grade _ _ ha₀
      have hdr := h.d_mem_iSup_ne hr
      rw [add_sub_cancel_right] at hda₀ hdr
      refine ⟨a₀, ha₀, (hzero _).2 ?_⟩
      rw [map_add] at hc ⊢
      have hind := ((GradedModule.isInternal_addSubgroup_iff _).1 h.grade_isInternal).1 e
      have := hind.le_bot (show d r ∈ maslovPiece M e ⊓ ⨆ j, ⨆ (_ : j ≠ e), maslovPiece M j from
        ⟨(add_mem_cancel_left hda₀).1 hc, hdr⟩)
      rw [AddSubgroup.mem_bot] at this
      rw [this, add_zero]
      exact sub_self _
    · obtain ⟨c, hc, hdc, hne⟩ := h₀
      refine ⟨c, hc, (hzero _).2 hdc, fun a _ ha => hne ⟨a, ?_⟩⟩
      exact (sub_eq_zero.1 ((hzero _).1 ha)).symm
  | insert k S hk ih =>
    have hX : ∀ (c : Γ →₀ MvPolynomial (Fin l) (ZMod 2)) x m,
        MvPolynomial.coeff m (((MvPolynomial.X k : MvPolynomial (Fin l) (ZMod 2)) • c) x) =
          if k ∈ m.support then MvPolynomial.coeff (m - single k 1) (c x) else 0 := fun c x m => by
      rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_X_mul']
    refine ih.step (U := DistribSMul.toAddMonoidHom _ (MvPolynomial.X k))
      (fun e c hc => h.d_mem_grade e c hc) (fun e c hc => h.X_smul_mem_grade k e c hc)
      (fun c => LinearMap.congr_fun h.d_comp_d c) (fun c => map_smul d _ c) (fun c hc y m hm => ?_)
      (fun c hc x m hm => ?_) (fun c hc x m hm => ?_)
      (fun c hc x m hm => ?_) (fun c x m hm => ?_) fun e c hc hcI => ?_
    · obtain ⟨x, m₁, hm₁, m₂, -, rfl⟩ :=
        exists_of_mem_support_map d (MvPolynomial.mem_support_iff.2 hm)
      obtain ⟨i, hi, hne⟩ := hc x m₁ (MvPolynomial.mem_support_iff.1 hm₁)
      exact ⟨i, hi, by simp [hne]⟩
    · rw [DistribSMul.toAddMonoidHom_apply, hX] at hm
      split_ifs at hm with hkm
      · obtain ⟨i, hi, hne⟩ := hc x _ hm
        exact ⟨i, hi, fun h0 => hne (by simp [h0])⟩
      · exact absurd rfl hm
    · obtain ⟨i, hi, hne⟩ := hc x (single k 1 + m) (by
        rwa [DistribSMul.toAddMonoidHom_apply, Finsupp.smul_apply, smul_eq_mul,
          MvPolynomial.coeff_X_mul])
      exact ⟨i, hi, by simpa [single_apply, show k ≠ i from fun h => hk (h ▸ hi)] using hne⟩
    · obtain ⟨i, hi, hne⟩ := hc x m hm
      exact ⟨i, Finset.mem_insert_of_mem hi, hne⟩
    · rw [DistribSMul.toAddMonoidHom_apply, hX] at hm
      split_ifs at hm with hkm
      · exact ⟨k, Finset.mem_insert_self k S, Finsupp.mem_support_iff.1 hkm⟩
      · exact absurd rfl hm
    · -- divide the monomials that contain the variable by it
      refine ⟨c.mapRange (fun p => p.divMonomial (single k 1)) (MvPolynomial.zero_divMonomial _),
        mem_maslovPiece_iff.2 fun x m hm => ?_, fun x m hm => ?_⟩
      · rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_divMonomial]
          at hm
        have := mem_maslovPiece_iff.1 hc x _ (MvPolynomial.mem_support_iff.2 hm)
        simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib] at this
        have h1 : ∑ i, ((single k 1 : Fin l →₀ ℕ) i : ℤ) = 1 := by simp [single_apply]
        omega
      · rw [DistribSMul.toAddMonoidHom_apply, Finsupp.sub_apply, MvPolynomial.coeff_sub, hX,
          Finsupp.mapRange_apply, MvPolynomial.coeff_divMonomial] at hm
        split_ifs at hm with hkm
        · rw [add_tsub_cancel_of_le, sub_self] at hm
          · exact absurd rfl hm
          · rw [Finsupp.single_le_iff]
            exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hkm)
        · rw [sub_zero] at hm
          obtain ⟨i, hi, hne⟩ := hcI x m hm
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact absurd (Finsupp.mem_support_iff.2 hne) hkm
          · exact ⟨i, hi, hne⟩

/-- **The top degree of the hat complex.**  If a filtered complex has its top class in degree zero,
so has the complex of the constant coefficients of its differential. -/
theorem isGreatest_classDegrees_of_minus [Finite Γ] {δ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}
    (hδ : ∀ x y, δ (single x 1) y = MvPolynomial.constantCoeff (d (single x 1) y))
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) d)
    (h₀ : ∃ c ∈ maslovPiece M 0, d c = 0 ∧ c ∉ LinearMap.range d)
    (hpos : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, d c = 0 → c ∈ LinearMap.range d) :
    IsGreatest (classDegrees δ M) 0 := by
  have := Fintype.ofFinite Γ
  -- the constant coefficients of a chain, and the chain with given constants
  let ε : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (Γ →₀ ZMod 2) :=
    mapRange.addMonoidHom (MvPolynomial.constantCoeff (R := ZMod 2) (σ := Fin l)).toAddMonoidHom
  let lift : (Γ →₀ ZMod 2) → (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) :=
    mapRange MvPolynomial.C (map_zero _)
  have hε : ∀ c x, ε c x = MvPolynomial.constantCoeff (c x) := fun c x => rfl
  have hlift : ∀ v, ε (lift v) = v := fun v => Finsupp.ext fun x =>
    MvPolynomial.constantCoeff_C _ _
  have hmem : ∀ {e : ℤ} {v : Γ →₀ ZMod 2}, v ∈ supported (ZMod 2) (ZMod 2) {x | M x = e} →
      lift v ∈ maslovPiece (l := l) M e := fun {e v} hv => mem_maslovPiece_iff.2 fun x m hm => by
    rw [show lift v x = MvPolynomial.C (v x) from rfl, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_C] at hm
    split_ifs at hm with h0
    · rw [← h0, ← show M x = e from hv (mem_support_iff.2 hm)]
      simp
    · exact absurd rfl hm
  have hcomm : ∀ c, ε (d c) = δ (ε c) := fun c => by
    refine Finsupp.ext fun y => ?_
    rw [hε]
    conv_lhs => rw [← Finsupp.univ_sum_single c, map_sum, Finsupp.finsetSum_apply, map_sum]
    conv_rhs => rw [← Finsupp.univ_sum_single (ε c), map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, ← hδ,
      ← smul_single_one x (ε c x), map_smul, Finsupp.smul_apply, smul_eq_mul, hε]
  have hI : ∀ c, c ∈ monomialSpan (G := Γ) (fun _ m => ∃ i ∈ (Finset.univ : Finset (Fin l)),
      m i ≠ 0) ↔ ε c = 0 := fun c => by
    refine ⟨fun hc => Finsupp.ext fun x => ?_, fun hc x m hm => ?_⟩
    · by_contra hne
      rw [hε, MvPolynomial.constantCoeff_eq] at hne
      obtain ⟨i, -, hi⟩ := hc x 0 hne
      exact hi rfl
    · by_contra hno
      push Not at hno
      obtain rfl : m = 0 := Finsupp.ext fun i => hno i (Finset.mem_univ i)
      exact hm (by rw [← MvPolynomial.constantCoeff_eq, ← hε, hc, Finsupp.zero_apply])
  obtain ⟨hup, c₀, hc₀, hdc₀, hne⟩ := hasTopModulo_monomialSpan h h₀ hpos Finset.univ
  have hc₀' : ε c₀ ∈ supported (ZMod 2) (ZMod 2) {x | M x = 0} := fun x hx => by
    have hx0 : MvPolynomial.coeff 0 (c₀ x) ≠ 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← hε]
      exact mem_support_iff.1 hx
    simpa using mem_maslovPiece_iff.1 hc₀ x 0 (MvPolynomial.mem_support_iff.2 hx0)
  refine ⟨⟨ε c₀, hc₀', ?_, ?_⟩, fun e he => ?_⟩
  · rw [← hcomm]
    exact (hI _).1 hdc₀
  · rintro ⟨v, hv⟩
    have hgr := SignedKnotFloer.supportedPart_of_homogeneous (f := δ) (N := M) (N' := M) (c := -1)
      (fun x y hy => by
        have hxy : M x = M y + 1 :=
          (grading_of_constantCoeff_ne_zero h (hδ x y ▸ mem_support_iff.1 hy)).1
        change M y = M x + -1
        omega) 1 v
    rw [hv, show (1 : ℤ) + -1 = 0 from rfl, supportedPart_eq_self hc₀'] at hgr
    refine hne (lift (supportedPart {x | M x = 1} v)) (hmem (supportedPart_mem _ v)) ((hI _).2 ?_)
    rw [map_sub, LinearMap.toAddMonoidHom_coe, hcomm, hlift, hgr, sub_self]
  · obtain ⟨c, hc, hdc, hrange⟩ := he
    by_contra hpos'
    obtain ⟨a, -, ha⟩ := hup e (not_le.1 hpos') (lift c) (hmem hc)
      ((hI _).2 ((hcomm _).trans (by rw [hlift, hdc])))
    have := (hI _).1 ha
    rw [map_sub, hlift, sub_eq_zero] at this
    exact hrange ⟨ε a, (this.trans (hcomm a)).symm⟩

end FurtherNotions.LinkKnotFloer

end
