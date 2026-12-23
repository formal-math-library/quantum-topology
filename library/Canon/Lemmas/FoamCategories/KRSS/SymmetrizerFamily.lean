import Canon.KnotsQuivers.SymmetrizerFamily
import Canon.Lemmas.Soergel.Symmetrizer.BlockGrowth
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Symmetrizer.Existence

/-!
# Families of symmetrizers exist and are unique up to homotopy

A family in the sense of `KnotsQuivers.IsSymmetrizerFamily` is obtained from a tower of
symmetrizers by the normalising shifts. Two families are homotopy equivalent member by member:
both members on `l + 1` strands are mapping cones with equivalent targets, and there are no chain
maps up to homotopy from the sources to either cone in the degrees that obstruct extending the
equivalence of the targets to the cones, since the cones kill the bimodules of all crossings.

## Main results

* `FoamCat.exists_kFamily_isSymmetrizerFamily`, `FoamCat.exists_isSymmetrizerFamily`.
* `FoamCat.htpyEquiv_of_isSymmetrizerFamily`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers

variable {k : Type} [CommRing k]

section Cone

variable {n : ℕ} {A A' B B' : BimoduleComplex k n}

/-- A homotopy equivalence of the second summands extends to a chain map of twisted direct sums
when the chain maps of bidegree `(0, 1)` from the first summand to the target vanish up to
homotopy. -/
theorem exists_chainMap_twist (φ : TwistMap A B) {T : BimoduleComplex k n}
    {f : B.carrier →ₗ[k] T.carrier} (hf : IsChainMap B T 0 0 f) (h : NullHom A T 0 1) :
    ∃ F : (twist A B φ).carrier →ₗ[k] T.carrier,
      IsChainMap (twist A B φ) T 0 0 F ∧ F ∘ₗ twist.inr = f := by
  have hG : IsChainMap A T 0 1 (f ∘ₗ φ.toFun) :=
    ⟨(hf.toIsBimodHom.comp φ.isBimodHom).congr_deg (add_zero _) (add_zero _), fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hf.comm,
        eq_neg_of_add_eq_zero_right (φ.anti x), map_neg]
      simp⟩
  obtain ⟨u, hu, hueq⟩ := h _ hG
  refine ⟨u ∘ₗ twist.fst + f ∘ₗ twist.snd, IsChainMap.of_comm
    (((hu.comp twist.fst_isBimodHom).congr_deg (by ring) (by ring)).add
      ((hf.toIsBimodHom.comp twist.snd_isBimodHom).congr_deg (by ring) (by ring))) fun m => ?_,
    LinearMap.ext fun y => by simp [twist.fst_inr, twist.snd_inr]⟩
  have h1 := hueq (twist.fst m)
  simp only [LinearMap.comp_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_smul, one_smul] at h1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, twist.fst_d, twist.snd_d, map_add, h1,
    hf.comm]
  abel

/-- A chain endomorphism of a twisted direct sum that is homotopic to the identity on the second
summand is homotopic to the identity when the chain maps of bidegree `(0, 0)` from the first
summand to the sum vanish up to homotopy. -/
theorem isNullHtpy_sub_id_twist (φ : TwistMap A B)
    {F : (twist A B φ).carrier →ₗ[k] (twist A B φ).carrier}
    (hF : IsChainMap (twist A B φ) (twist A B φ) 0 0 F)
    (hB : IsNullHtpy B (twist A B φ) 0 0 ((F - LinearMap.id) ∘ₗ twist.inr))
    (h : NullHom A (twist A B φ) 0 0) :
    IsNullHtpy (twist A B φ) (twist A B φ) 0 0 (F - LinearMap.id) := by
  obtain ⟨D, hD⟩ : ∃ D : (twist A B φ).carrier →ₗ[k] (twist A B φ).carrier,
      D = F - LinearMap.id := ⟨_, rfl⟩
  rw [← hD] at hB ⊢
  have hDc : IsChainMap (twist A B φ) (twist A B φ) 0 0 D :=
    hD ▸ hF.sub (IsChainMap.id (twist A B φ))
  obtain ⟨v, hv, hveq⟩ := hB
  have hH : IsBimodHom (twist A B φ) (twist A B φ) 0 (0 - 1) (v ∘ₗ twist.snd) :=
    (hv.comp twist.snd_isBimodHom).congr_deg (by ring) (by ring)
  obtain ⟨N, hN⟩ : ∃ N : (twist A B φ).carrier →ₗ[k] (twist A B φ).carrier,
      N = (twist A B φ).d ∘ₗ (v ∘ₗ twist.snd) + (v ∘ₗ twist.snd) ∘ₗ (twist A B φ).d := ⟨_, rfl⟩
  have hNnull : IsNullHtpy (twist A B φ) (twist A B φ) 0 0 N :=
    ⟨v ∘ₗ twist.snd, hH, fun m => by simp [hN]⟩
  have h2 : ∀ y, (D - N) (twist.inr y) = 0 := fun y => by
    have h3 := hveq y
    simp only [LinearMap.comp_apply, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul] at h3
    simp [hN, h3, twist.d_inr, twist.snd_inr]
  have hG : IsChainMap A (twist A B φ) 0 0 ((D - N) ∘ₗ twist.inl) := by
    refine IsChainMap.of_comm (((hDc.sub hNnull.isChainMap).toIsBimodHom.comp
      twist.inl_isBimodHom).congr_deg (by ring) (by ring)) fun x => ?_
    have h1 := (hDc.sub hNnull.isChainMap).comm (twist.inl x)
    rw [twist.d_inl, map_add, h2, add_zero] at h1
    exact h1
  have h' : IsNullHtpy (twist A B φ) (twist A B φ) 0 0
      (((D - N) ∘ₗ twist.inl) ∘ₗ twist.fst) :=
    ((h _ hG).comp_right twist.fst_isChainMap).congr_deg (by ring) (by ring)
  have he : D = ((D - N) ∘ₗ twist.inl) ∘ₗ twist.fst + N :=
    LinearMap.ext fun m => by
      have h4 : (D - N) m =
          (D - N) (twist.inl (twist.fst m)) := by
        conv_lhs => rw [← twist.inl_fst_add_inr_snd m, map_add, h2, add_zero]
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← h4]
      simp
  rw [he]
  exact h'.add hNnull

/-- Two twisted direct sums with homotopy equivalent second summands are homotopy equivalent when
the chain maps of bidegree `(0, 1)` from each first summand to the other sum and of bidegree
`(0, 0)` to its own sum vanish up to homotopy. -/
theorem htpyEquiv_twist_of_htpyEquiv_right (φ : TwistMap A B) (φ' : TwistMap A' B')
    (e : HtpyEquiv B B') (h₁ : NullHom A (twist A' B' φ') 0 1)
    (h₁' : NullHom A' (twist A B φ) 0 1) (h₀ : NullHom A (twist A B φ) 0 0)
    (h₀' : NullHom A' (twist A' B' φ') 0 0) : HtpyEquiv (twist A B φ) (twist A' B' φ') := by
  obtain ⟨e⟩ := e
  obtain ⟨F, hF, hFr⟩ := exists_chainMap_twist φ
    ((twist.inr_isChainMap.comp e.isChainMap_f).congr_deg (add_zero 0) (add_zero 0)) h₁
  obtain ⟨G, hG, hGr⟩ := exists_chainMap_twist φ'
    ((twist.inr_isChainMap.comp e.isChainMap_g).congr_deg (add_zero 0) (add_zero 0)) h₁'
  have hgf := isNullHtpy_sub_id_twist φ
    ((hG.comp hF).congr_deg (add_zero 0) (add_zero 0)) ?_ h₀
  have hfg := isNullHtpy_sub_id_twist φ'
    ((hF.comp hG).congr_deg (add_zero 0) (add_zero 0)) ?_ h₀'
  · obtain ⟨h, hh, hheq⟩ := hgf
    obtain ⟨h', hh', hheq'⟩ := hfg
    exact ⟨{
      f := F
      g := G
      h := h
      h' := h'
      hf := hF.toIsBimodHom
      hg := hG.toIsBimodHom
      hh := hh.congr_deg rfl (by norm_num)
      hh' := hh'.congr_deg rfl (by norm_num)
      f_d := hF.comm
      g_d := hG.comm
      gf := fun m => by simpa using hheq m
      fg := fun m => by simpa using hheq' m }⟩
  · have h := (IsNullHtpy.comp_left (twist.inr_isChainMap (φ := φ')) e.isNullHtpy_fg).congr_deg
      (add_zero 0) (add_zero 0)
    convert h using 1
    ext y
    have h1 := LinearMap.congr_fun hGr y
    have h2 := LinearMap.congr_fun hFr (e.g y)
    simp only [LinearMap.comp_apply] at h1 h2
    simp [h1, h2]
  · have h := (IsNullHtpy.comp_left (twist.inr_isChainMap (φ := φ)) e.isNullHtpy_gf).congr_deg
      (add_zero 0) (add_zero 0)
    convert h using 1
    ext y
    have h1 := LinearMap.congr_fun hFr y
    have h2 := LinearMap.congr_fun hGr (e.f y)
    simp only [LinearMap.comp_apply] at h1 h2
    simp [h1, h2]

end Cone

section Step

variable {m : ℕ} {K : BimoduleComplex k (m + 1)}

/-- The target of the cone on `m + 2` strands: `σ_0 ⋯ σ_m` acting on the extension of `K`. -/
theorem nullHom_extend_cone {C : BimoduleComplex k (m + 2)}
    (hkill : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))
    (hext : ∀ a b : ℤ, b < 0 → NullHom K K a b)
    (hC : IsCone C
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend))
    (a b : ℤ) (hb : b < m + 1) : NullHom K.extend C a b := by
  have hK : ∀ x : Fin (m + 2 - 1), x.val < m →
      Contractible ((soergel k (m + 2) x).tensor K.extend) := fun x hx =>
    contractible_soergel_tensor_extend (⟨x.val, hx⟩ : Fin (m + 1 - 1)) (hkill _)
  have hL : ∀ e : Bool, ∀ x ∈ rising (m + 2) 0 m e, x.1.val < m := fun e x hx => by
    have h := val_lt_of_mem_rising hx
    omega
  have hR : ∀ x ∈ ([] : List (Fin (m + 2 - 1) × Bool)), x.1.val < m := fun x hx =>
    absurd hx List.not_mem_nil
  have hword : ∀ e : Bool, rising (m + 2) 0 (m + 1) e =
      rising (m + 2) 0 m e ++ [(lastCrossing m, e)] := fun e => by
    rw [rising_succ (m + 2) 0 m e (by omega)]
    exact congrArg (fun x => rising (m + 2) 0 m e ++ [(x, e)]) (Fin.ext (Nat.zero_add m))
  obtain ⟨φ, e⟩ := hC
  refine NullHom.of_htpyEquiv_right e.symm (NullHom.twist_right φ
    (NullHom.shift_right_iff.2 (NullHom.shift_right_iff.2 ?_)) ?_)
  · rw [← NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor K.extend _), hword]
    exact nullHom_extend_wordTensor_neg hK (hL false) hR _ _
  · rw [← NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor K.extend _), hword,
      nullHom_extend_wordTensor_pos_iff hK (hL true) hR, wordExp_rising _ _ _ _ (by omega),
      wordExp_nil]
    exact hext _ _ (by simp only [if_true]; omega)

/-- Homotopy equivalent complexes grow to homotopy equivalent cones. -/
theorem htpyEquiv_cone {K' : BimoduleComplex k (m + 1)} {C C' : BimoduleComplex k (m + 2)}
    (hkill : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))
    (hext : ∀ a b : ℤ, b < 0 → NullHom K K a b) (e : HtpyEquiv K K')
    (hkill' : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K'))
    (hC : IsCone C
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend))
    (hC' : IsCone C'
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K'.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K'.extend))
    (hCkill : ∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor C))
    (hCkill' : ∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor C')) :
    HtpyEquiv C C' := by
  have hext' : ∀ a b : ℤ, b < 0 → NullHom K' K' a b := fun a b hb =>
    NullHom.of_htpyEquiv_left e (NullHom.of_htpyEquiv_right e (hext a b hb))
  have hKC := nullHom_extend_cone hkill hext hC
  have hKC' := nullHom_extend_cone hkill' hext' hC'
  obtain ⟨φ, eC⟩ := hC
  obtain ⟨φ', eC'⟩ := hC'
  have hsrc : ∀ {L : BimoduleComplex k (m + 1)} {D : BimoduleComplex k (m + 2)},
      (∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor D)) →
      (∀ a b : ℤ, b < m + 1 → NullHom L.extend D a b) → ∀ b : ℤ, b ≤ 1 →
      NullHom ((((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor
        L.extend).shift 2 0).shift 0 (-1)) D 0 b := fun {L D} hD hLD b hb => by
    rw [NullHom.shift_left_iff, NullHom.shift_left_iff,
      ← NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor L.extend _),
      nullHom_wordTensor_left_iff_of_contractible hD, wordExp_rising _ _ _ _ (by omega)]
    exact hLD _ _ (by simp only [Bool.false_eq_true, if_false]; omega)
  refine eC.trans ((htpyEquiv_twist_of_htpyEquiv_right φ φ' ((HtpyEquiv.refl _).tensor e.extend)
    ?_ ?_ ?_ ?_).trans eC'.symm)
  · exact NullHom.of_htpyEquiv_right eC' (hsrc hCkill'
      (fun a b hb => NullHom.of_htpyEquiv_left e.symm.extend (hKC' a b hb)) 1 le_rfl)
  · exact NullHom.of_htpyEquiv_right eC (hsrc hCkill
      (fun a b hb => NullHom.of_htpyEquiv_left e.extend (hKC a b hb)) 1 le_rfl)
  · exact NullHom.of_htpyEquiv_right eC (hsrc hCkill hKC 0 zero_le_one)
  · exact NullHom.of_htpyEquiv_right eC' (hsrc hCkill' hKC' 0 zero_le_one)

end Step

/-- A complex killed on the left stays so after a shift. -/
theorem contractible_soergel_tensor_shift {n : ℕ} {M : BimoduleComplex k n} {i : Fin (n - 1)}
    (h : Contractible ((soergel k n i).tensor M)) (a b : ℤ) :
    Contractible ((soergel k n i).tensor (M.shift a b)) :=
  Contractible.of_htpyEquiv (HtpyEquiv.tensorShift _ _ a b).symm (h.shift a b)

/-- The members of a family of symmetrizers have no chain maps to themselves of negative
homological degree, up to homotopy. -/
theorem nullHom_self_of_isSymmetrizerFamily {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) : ∀ m : ℕ, ∀ a b : ℤ, b < 0 → NullHom (K (m + 1)) (K (m + 1)) a b
  | 0, a, b, hb => NullHom.of_htpyEquiv_left hK.1.symm
      (NullHom.of_htpyEquiv_right hK.1.symm (nullHom_regular_regular a (by omega)))
  | m + 1, a, b, hb => by
    have h := nullHom_self_of_isCone (fun i => (hK.2.1 (m + 1) i).1)
      (nullHom_self_of_isSymmetrizerFamily hK m) (hK.2.2 (m + 1) (by omega))
      (fun i => contractible_soergel_tensor_shift (hK.2.1 (m + 2) i).1 _ _) a b hb
    have h' := NullHom.shift_right_iff.1 (NullHom.shift_left_iff.1
      (h.congr_deg rfl rfl))
    exact h'.congr_deg (by ring) (by ring)

/-- Two families of symmetrizers are homotopy equivalent on every positive number of strands. -/
theorem htpyEquiv_of_isSymmetrizerFamily {K K' : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) (hK' : IsSymmetrizerFamily K') :
    ∀ l : ℕ, 1 ≤ l → HtpyEquiv (K l) (K' l)
  | 1, _ => hK.1.trans hK'.1.symm
  | m + 2, _ => by
    have e := htpyEquiv_cone (fun i => (hK.2.1 (m + 1) i).1)
      (nullHom_self_of_isSymmetrizerFamily hK m)
      (htpyEquiv_of_isSymmetrizerFamily hK hK' (m + 1) (by omega))
      (fun i => (hK'.2.1 (m + 1) i).1) (hK.2.2 (m + 1) (by omega)) (hK'.2.2 (m + 1) (by omega))
      (fun i => contractible_soergel_tensor_shift (hK.2.1 (m + 2) i).1 _ _)
      (fun i => contractible_soergel_tensor_shift (hK'.2.1 (m + 2) i).1 _ _)
    have hun : ∀ L : BimoduleComplex k (m + 2), HtpyEquiv
        ((L.shift ((m + 1 : ℕ) : ℤ) (-((m + 1 : ℕ) : ℤ))).shift
          (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)) L := fun L =>
      (HtpyEquiv.shift_shift L _ _ _ _ (add_neg_cancel _) (neg_add_cancel _)).trans
        (HtpyEquiv.shift_zero L)
    exact ((hun _).symm.trans (e.shift _ _)).trans (hun _)

/-- The family of symmetrizers of a tower, with its normalising shifts. -/
theorem exists_kFamily_isSymmetrizerFamily (k : Type) [CommRing k] :
    ∃ fam : KFamily k, IsSymmetrizerFamily fam.KE ∧ ∀ l, (fam.K l).RightFree := by
  obtain ⟨T⟩ := nonempty_kTower k
  refine ⟨T.toKFamily, ⟨?_, fun l i => ⟨?_, ?_⟩, fun l hl => ?_⟩, T.rightFree⟩
  · have h : (T.K 1).shift (-((1 : ℕ).choose 2 : ℤ)) ((1 : ℕ).choose 2 : ℤ) =
        (T.K 1).shift 0 0 := by simp
    show HtpyEquiv ((T.K 1).shift _ _) (regular k 1)
    rw [h]
    exact (HtpyEquiv.shift_zero _).trans T.one
  · exact contractible_soergel_tensor_shift (T.kill l i) _ _
  · exact Contractible.of_htpyEquiv (HtpyEquiv.symm ⟨HtpyData.shiftTensor _ _ _ _⟩)
      ((T.contractible_tensor_soergel l i).shift _ _)
  · have hchoose : ((l + 1).choose 2 : ℤ) = (l.choose 2 : ℤ) + l := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
    have hmove : ∀ e : Bool, HtpyEquiv
        (((rouquierEH k (l + 1) (rising (l + 1) 0 l e)).tensor (T.K l).extend).shift
          (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ))
        ((rouquierEH k (l + 1) (rising (l + 1) 0 l e)).tensor
          ((T.K l).shift (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ)).extend) := fun e =>
      ((HtpyEquiv.refl _).tensor (HtpyEquiv.extend_shift _ _ _)).trans
        (HtpyEquiv.tensorShift _ _ _ _) |>.symm
    refine IsCone.of_htpyEquiv (((T.grow l hl).shift _ _).congr
      ((HtpyEquiv.shift_comm _ _ _ _ _).trans ((hmove false).shift 2 0)) (hmove true)) ?_
    exact HtpyEquiv.shift_shift _ _ _ _ _ (by rw [hchoose]; ring) (by rw [hchoose]; ring)

/-- Families of symmetrizers that are free on the right exist. -/
theorem exists_isSymmetrizerFamily (k : Type) [CommRing k] :
    ∃ K : (l : ℕ) → BimoduleComplex k l, IsSymmetrizerFamily K ∧ ∀ l, (K l).RightFree := by
  obtain ⟨fam, h, hfree⟩ := exists_kFamily_isSymmetrizerFamily k
  exact ⟨fam.KE, h, fun l => (hfree l).shift _ _⟩

end FoamCat
