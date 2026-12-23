/-
A charged sector: conjugation with an endless string.
-/
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ChargedSector.LimitSector
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ChargedSector.RingModel

/-!
# The charged sector of an endless string

In the representation by entangled rings a string chooses one site in each ring from some one
on, and conjugation with its first links converges strongly on the whole auxiliary algebra. The
limit is a sector: localised in any cone over the string and moved to any other cone by the limit
of the products of the two strings. It is its own inverse and is disjoint from the identity, as
it changes the sign of every far chosen site, which fixes all configurations. So no unitary
implements it, as for the charges of the toric code.

## Main definitions

* `HigherFusion.WalkerWang.IsStringIn`: the strings over a set of sites.

## Main results

* `HigherFusion.WalkerWang.exists_chargedSector`
* `HigherFusion.WalkerWang.exists_sector_disjoint_vacuum`
* `HigherFusion.WalkerWang.one_le_localDim_semionTheory`,
  `HigherFusion.WalkerWang.localDim_semionTheory_ringSite`: the semion model meets the hypotheses.
-/

open Quantum.Lattice Filter Topology

namespace HigherFusion.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section PartialProd

variable {R : Type*} [Monoid R]

/-- The product of the first links, the last one to the right. -/
def partialProd (f : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => partialProd f m * f m

/-- It commutes with whatever commutes with all links. -/
theorem commute_partialProd {f : ℕ → R} {x : R} (h : ∀ k, Commute x (f k)) :
    ∀ m, Commute x (partialProd f m)
  | 0 => Commute.one_right x
  | m + 1 => (commute_partialProd h m).mul_right (h m)

/-- The products of two commuting sequences multiply. -/
theorem partialProd_mul {f g : ℕ → R} (h : ∀ j k, Commute (g j) (f k)) :
    ∀ m, partialProd (fun k => f k * g k) m = partialProd f m * partialProd g m
  | 0 => (mul_one _).symm
  | m + 1 => by
    have hc : Commute (partialProd g m) (f m) :=
      (commute_partialProd (fun k => (h k m).symm) m).symm
    rw [partialProd, partialProd, partialProd, partialProd_mul h m, mul_assoc,
      ← mul_assoc (partialProd g m), hc.eq]
    simp only [mul_assoc]

end PartialProd

variable (hd : ∀ s, 1 ≤ localDim T s) (h2 : ∀ c, localDim T (ringSite c) = 2)

/-- The representation by the operators on configurations. -/
noncomputable abbrev ringRep : configAlgebra (localDim T) →⋆ₐ[ℂ]
    (ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) :=
  (configAlgebra (localDim T)).subtype

/-- A string over `Γ`: in each ring a link there or none, and a link in all rings but finitely
many. -/
def IsStringIn (Γ : Set Site) (b : ℕ → configAlgebra (localDim T)) : Prop :=
  (∀ k, b k = 1 ∨ ∃ c, ringIndex (ringSite c) = k ∧ ringSite c ∈ Γ ∧ b k = stringOp hd h2 c) ∧
    ∃ N, ∀ k ≥ N, ∃ c, ringIndex (ringSite c) = k ∧ b k = stringOp hd h2 c

variable {hd h2}

/-- A string over a set is one over any larger set. -/
theorem IsStringIn.mono {Γ Γ' : Set Site} {b} (hb : IsStringIn hd h2 Γ b) (h : Γ ⊆ Γ') :
    IsStringIn hd h2 Γ' b :=
  ⟨fun k => (hb.1 k).imp_right fun ⟨c, hk, hc, e⟩ => ⟨c, hk, h hc, e⟩, hb.2⟩

/-- The links of strings are self-adjoint involutions. -/
theorem IsStringIn.involution {Γ : Set Site} {b} (hb : IsStringIn hd h2 Γ b) (k : ℕ) :
    b k * b k = 1 ∧ star (b k) = b k := by
  rcases hb.1 k with h | ⟨c, -, -, h⟩
  · simp [h]
  · exact h ▸ stringOp_mul_self hd h2 c

/-- The links of strings commute. -/
theorem IsStringIn.commute {Γ Γ' : Set Site} {a b} (ha : IsStringIn hd h2 Γ a)
    (hb : IsStringIn hd h2 Γ' b) (j k : ℕ) : Commute (a j) (b k) := by
  rcases ha.1 j with h | ⟨c, -, -, h⟩ <;> rw [h]
  · exact Commute.one_left _
  rcases hb.1 k with h' | ⟨c', -, -, h'⟩ <;> rw [h']
  · exact Commute.one_right _
  · exact commute_stringOp hd h2 c c'

/-- The products of links are observables of the sites under the string. -/
theorem IsStringIn.partialProd_mem {Γ : Set Site} {b} (hb : IsStringIn hd h2 Γ b) :
    ∀ m, partialProd b m ∈ (isQuasiLocalAlgebra_ringEmbed hd h2).regionAlgebra Γ
  | 0 => one_mem _
  | m + 1 => mul_mem (hb.partialProd_mem m) <| by
    rcases hb.1 m with h | ⟨c, -, hc, h⟩ <;> rw [h]
    · exact one_mem _
    · obtain ⟨a, ha⟩ := exists_ringEmbed_eq_stringOp hd h2 c
      rw [← ha]
      exact apply_mem_regionAlgebra _ _ (by simpa using hc) a

/-- The products of links are self-adjoint involutions. -/
theorem IsStringIn.partialProd_involution {Γ : Set Site} {b} (hb : IsStringIn hd h2 Γ b) :
    ∀ m, partialProd b m * partialProd b m = 1 ∧ star (partialProd b m) = partialProd b m
  | 0 => ⟨one_mul _, star_one _⟩
  | m + 1 => by
    obtain ⟨h₁, h₂⟩ := hb.partialProd_involution m
    obtain ⟨h₃, h₄⟩ := hb.involution m
    have hc : Commute (b m) (partialProd b m) := commute_partialProd (fun k => hb.commute hb m k) m
    refine ⟨?_, ?_⟩
    · rw [partialProd, mul_assoc, ← mul_assoc (b m), hc.eq, mul_assoc (partialProd b m), h₃,
        mul_one, h₁]
    · rw [partialProd, star_mul, h₂, h₄, hc.eq]

/-- The conjugations along one string. -/
noncomputable def IsStringIn.seq {Γ : Set Site} {b} (hb : IsStringIn hd h2 Γ b) :
    InvolutionSeq (ConfigSpace (localDim T)) where
  op m := ringRep (partialProd b m)
  mul_self m := by rw [← map_mul, (hb.partialProd_involution m).1, map_one]
  star_eq m := by rw [← map_star, (hb.partialProd_involution m).2]

variable (hd h2) in
/-- Every cone holds a string. -/
theorem exists_isStringIn {θ₀ : ℝ} (C : Cone θ₀) : ∃ b, IsStringIn hd h2 C.sites b := by
  classical
  obtain ⟨N, hN⟩ := C.exists_ringSite_mem
  choose f hf using hN
  refine ⟨fun k => if h : N ≤ k then stringOp hd h2 (f k h) else 1, fun k => ?_, N, fun k hk => ?_⟩
  · by_cases h : N ≤ k
    · exact .inr ⟨f k h, (hf k h).1, (hf k h).2, dif_pos h⟩
    · exact .inl (dif_neg h)
  · exact ⟨f k hk, (hf k hk).1, dif_pos hk⟩

/-- Two strings together have a strong limit, in the von Neumann algebra of the region under
them, that implements the first one on what commutes with the second. -/
theorem IsStringIn.exists_pairLimit {Γ : Set Site} {a b} (ha : IsStringIn hd h2 Γ a)
    (hb : IsStringIn hd h2 Γ b) :
    ∃ L ∈ regionVonNeumann (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep Γ,
      L * L = 1 ∧ star L = L ∧ (∀ m, Commute L (hb.seq.op m)) ∧
      ∀ x, (∀ m, Commute x (hb.seq.op m)) → ha.seq.ConjTendsto x (L * x * L) := by
  classical
  have hab : ∀ m, Commute (partialProd a m) (partialProd b m) := fun m =>
    commute_partialProd (fun k => (commute_partialProd (fun j => hb.commute ha k j) m).symm) m
  let Q : InvolutionSeq (ConfigSpace (localDim T)) :=
    { op := fun m => ha.seq.op m * hb.seq.op m
      mul_self := fun m => by
        have hc : Commute (ha.seq.op m) (hb.seq.op m) := (hab m).map ringRep
        rw [mul_assoc, ← mul_assoc (hb.seq.op m), ← hc.eq, mul_assoc (ha.seq.op m), hb.seq.mul_self,
          mul_one, ha.seq.mul_self]
      star_eq := fun m => by
        have hc : Commute (ha.seq.op m) (hb.seq.op m) := (hab m).map ringRep
        rw [star_mul, ha.seq.star_eq, hb.seq.star_eq, hc.eq] }
  have hQ : ∀ m, Q.op m = ringRep (partialProd a m * partialProd b m) := fun m =>
    (map_mul ringRep _ _).symm
  obtain ⟨L, hL⟩ := InvolutionSeq.exists_limit Q fun τ => by
    obtain ⟨Na, hNa⟩ := ha.2
    obtain ⟨Nb, hNb⟩ := hb.2
    obtain ⟨K, hK⟩ := exists_stringOp_mul_single hd h2 τ
    refine ⟨max (max Na Nb) K, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      simp only [max_le_iff] at hm
      obtain ⟨c, hc, hca⟩ := hNa m hm.1.1
      obtain ⟨c', hc', hcb⟩ := hNb m hm.1.2
      have hfix : ringRep (a m * b m) (lp.single 2 τ 1) = lp.single 2 τ (1 : ℂ) := by
        rw [hca, hcb]
        exact hK c c' (hc.trans hc'.symm) (hc.symm ▸ hm.2)
      rw [← ih, hQ, hQ, ← partialProd_mul (fun j k => hb.commute ha j k),
        ← partialProd_mul (fun j k => hb.commute ha j k), partialProd, map_mul, mul_apply_eq_comp,
        hfix]
  refine ⟨L, mem_regionVonNeumann_of_tendstoOp hL fun m =>
    ⟨_, mul_mem (ha.partialProd_mem m) (hb.partialProd_mem m), hQ m⟩, hL.mul_self, hL.star_eq,
    fun m => (hL.commute fun k => ?_).symm, fun x hx v => (hL.conjTendsto x v).congr fun m => ?_⟩
  · rw [hQ]
    exact (((commute_partialProd (fun j => (commute_partialProd (fun i => ha.commute hb j i)
      m).symm) k).mul_right (commute_partialProd (fun j => (commute_partialProd
        (fun i => hb.commute hb j i) m).symm) k))).map ringRep
  · have hc : Commute (ha.seq.op m) (hb.seq.op m) := (hab m).map ringRep
    change (Q.op m * x * Q.op m) v = (ha.seq.op m * x * ha.seq.op m) v
    congr 1
    calc Q.op m * x * Q.op m
        = ha.seq.op m * (hb.seq.op m * x) * (hb.seq.op m * ha.seq.op m) := by
          change ha.seq.op m * hb.seq.op m * x * (ha.seq.op m * hb.seq.op m) = _
          nth_rewrite 2 [hc.eq]
          simp only [mul_assoc]
      _ = ha.seq.op m * x * (hb.seq.op m * hb.seq.op m) * ha.seq.op m := by
          rw [← (hx m).eq]; simp only [mul_assoc]
      _ = ha.seq.op m * x * ha.seq.op m := by rw [hb.seq.mul_self, mul_one]

/-- A link turns the sign at the chosen site of a ring to minus itself exactly in that ring. -/
theorem IsStringIn.conj_sign {Γ : Set Site} {a} (ha : IsStringIn hd h2 Γ a) {N : ℕ}
    (hN : ∀ k ≥ N, ∃ c, ringIndex (ringSite c) = k ∧ a k = stringOp hd h2 c) {n : ℕ} (hn : N ≤ n)
    (k : ℕ) : a k * signAt (hubSite n) (h2 _) * a k =
      if k = n then -signAt (hubSite n) (h2 _) else signAt (hubSite n) (h2 _) := by
  by_cases hk : k = n
  · subst hk
    obtain ⟨c, hc, e⟩ := hN k hn
    rw [e, stringOp_conj_sign, hc]
  rcases ha.1 k with h | ⟨c, hc, -, h⟩
  · rw [h, one_mul, mul_one, if_neg hk]
  · rw [h, stringOp_conj_sign, hc]

/-- Past a far ring the links of a string change the sign at its chosen site. -/
theorem IsStringIn.partialProd_conj_sign {Γ : Set Site} {a} (ha : IsStringIn hd h2 Γ a) {N : ℕ}
    (hN : ∀ k ≥ N, ∃ c, ringIndex (ringSite c) = k ∧ a k = stringOp hd h2 c) {n : ℕ} (hn : N ≤ n) :
    ∀ m, partialProd a m * signAt (hubSite n) (h2 _) * partialProd a m =
      if n < m then -signAt (hubSite n) (h2 _) else signAt (hubSite n) (h2 _)
  | 0 => by simp [partialProd]
  | m + 1 => by
    have hc : Commute (a m) (partialProd a m) := commute_partialProd (fun k => ha.commute ha m k) m
    set z := signAt (hubSite n) (h2 _)
    rw [partialProd, show partialProd a m * a m * z * (partialProd a m * a m) =
      a m * (partialProd a m * z * partialProd a m) * a m by
        rw [← hc.eq]
        simp only [mul_assoc]
        rw [hc.eq], ha.partialProd_conj_sign hN hn m]
    rcases lt_trichotomy n m with h | rfl | h
    · rw [if_pos h, mul_neg, neg_mul, ha.conj_sign hN hn, if_neg h.ne', if_pos (by omega)]
    · rw [if_neg (lt_irrefl _), ha.conj_sign hN hn, if_pos rfl, if_pos (by omega)]
    · rw [if_neg (by omega), ha.conj_sign hN hn, if_neg h.ne, if_neg (by omega)]

variable (hd h2) (θ₀ : ℝ)

/-- The auxiliary algebra in the representation by entangled rings. -/
noncomputable abbrev ringAux : StarSubalgebra ℂ
    (ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) :=
  auxiliaryAlgebra (θ₀ := θ₀) (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep

/-- **A charged sector exists.** It is the strong limit of conjugations with unitaries of one
cone, its own inverse, and changes the signs of all far chosen sites. -/
theorem exists_chargedSector :
    ∃ ρ : ringAux hd h2 θ₀ →⋆ₐ[ℂ] ringAux hd h2 θ₀,
      IsSector (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep ρ ∧
      (∀ x, ρ (ρ x) = x) ∧
      (∃ C : Cone θ₀, ∃ F : ℕ → configAlgebra (localDim T),
        (∀ m, F m ∈ (isQuasiLocalAlgebra_ringEmbed hd h2).regionAlgebra C.sites ∧
          F m ∈ unitary (configAlgebra (localDim T))) ∧
        ∀ (x : ringAux hd h2 θ₀) v, Tendsto (fun m => ringRep (F m)
          ((x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T))
            (star (ringRep (F m)) v))) atTop
          (𝓝 ((ρ x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) v))) ∧
      ∃ N, ∀ n ≥ N, ∀ x : ringAux hd h2 θ₀,
        (x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) =
          ringRep (signAt (hubSite n) (h2 _)) → ρ x = -x := by
  obtain ⟨C₀, -⟩ := Cone.exists_subset_sites θ₀ (∅ : Finset Site)
  obtain ⟨a, ha⟩ := exists_isStringIn hd h2 C₀
  obtain ⟨ρ, hsec, hinv, hρ⟩ := exists_sector_of_conjTendsto
    (hι := isQuasiLocalAlgebra_ringEmbed hd h2) (π := ringRep) (P := ha.seq) (C₀ := C₀)
    (fun m => ⟨partialProd a m, ha.partialProd_mem m, rfl⟩) fun C => by
      obtain ⟨b, hb⟩ := exists_isStringIn hd h2 C
      obtain ⟨D, hD₀, hD⟩ := C₀.exists_supset C
      obtain ⟨L, hL, h₁, h₂, h₃, h₄⟩ := (ha.mono hD₀).exists_pairLimit (hb.mono hD)
      exact ⟨L, partialProd b, mem_auxiliaryAlgebra_of_cone _ _ D hL, h₁, h₂,
        hb.partialProd_mem, h₃, h₄⟩
  obtain ⟨N, hN⟩ := ha.2
  refine ⟨ρ, hsec, hinv, ⟨C₀, partialProd a, fun m => ⟨ha.partialProd_mem m, ?_⟩, fun x v => ?_⟩,
    N, fun n hn x hx => Subtype.ext ((hρ x).unique fun v => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := ha.partialProd_involution m
    exact Unitary.mem_iff.2 ⟨by rw [h₂, h₁], by rw [h₂, h₁]⟩
  · refine (hρ x v).congr fun m => ?_
    rw [← map_star, (ha.partialProd_involution m).2]
    rfl
  · refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun m hm => ?_
    change (ha.seq.op m * (x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) *
      ha.seq.op m) v = _
    rw [hx, show ha.seq.op m = ringRep (partialProd a m) from rfl, ← map_mul, ← map_mul,
      ha.partialProd_conj_sign hN hn, if_pos (show n < m from hm), map_neg, ← hx]
    rfl

omit hd in
open scoped Classical in
/-- An operator that anticommutes with all far chosen signs, up to their fixing of each
configuration, is zero. -/
theorem eq_zero_of_sign_anticommute {t : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)}
    {N : ℕ} (ht : ∀ n ≥ N, ∀ v, t (ringRep (signAt (hubSite n) (h2 _)) v) =
      -(ringRep (signAt (hubSite n) (h2 _)) (t v))) : t = 0 := by
  refine clm_ext_single fun σ τ => ?_
  set n := max N ((σ.2.toFinset ∪ τ.2.toFinset).sup ringIndex + 1) with hn
  have hzero : ∀ μ : FiniteConfig (localDim T), μ.2.toFinset ⊆ σ.2.toFinset ∪ τ.2.toFinset →
      (μ.1 (hubSite n) : ℕ) = 0 := fun μ hμ => by
    by_contra hne
    have h1 := Finset.le_sup (f := ringIndex) (hμ (μ.2.mem_toFinset.2 hne))
    rw [ringIndex_hubSite] at h1
    omega
  set z := ringRep (signAt (hubSite n) (h2 _)) with hz
  have hs : star z = z := by
    rw [hz, ← map_star, (siteMatrix_products _ _).2.2.2.2.2.1]
  have hfix : ∀ μ : FiniteConfig (localDim T), μ.2.toFinset ⊆ σ.2.toFinset ∪ τ.2.toFinset →
      z (lp.single 2 μ 1) = lp.single 2 μ (1 : ℂ) := fun μ hμ =>
    signAt_single _ _ (hzero μ hμ)
  have hzσ : ∀ f : ConfigSpace (localDim T), z f σ = f σ := fun f => by
    have e1 := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : FiniteConfig (localDim T) => ℂ) σ
      (1 : ℂ) (z f)
    have e2 := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : FiniteConfig (localDim T) => ℂ) σ
      (1 : ℂ) f
    rw [← hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      hfix σ Finset.subset_union_left, e2, ← ContinuousLinearMap.star_eq_adjoint, hs] at e1
    simpa using e1.symm
  have h1 := congrArg (fun f : ConfigSpace (localDim T) => f σ)
    (ht n (le_max_left _ _) (lp.single 2 τ 1))
  change t (z (lp.single 2 τ 1)) σ = (-(z (t (lp.single 2 τ 1))) : ConfigSpace (localDim T)) σ at h1
  rw [hfix τ Finset.subset_union_right, lp.coeFn_neg, Pi.neg_apply, hzσ] at h1
  simpa using (self_eq_neg.1 h1 :)

/-- **A sector disjoint from the vacuum.** No nonzero bounded operator intertwines the identity
with it, so it has no nonzero intertwiner with the identity either way, and no unitary of the
auxiliary algebra implements it. -/
theorem exists_sector_disjoint_vacuum :
    ∃ ρ : ringAux hd h2 θ₀ →⋆ₐ[ℂ] ringAux hd h2 θ₀,
      IsSector (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep ρ ∧
      (∀ x, ρ (ρ x) = x) ∧
      (∀ t : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T),
        (∀ x : ringAux hd h2 θ₀,
          t * (x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) =
            (ρ x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) * t) → t = 0) ∧
      (∀ t, IsIntertwiner (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep
        (StarAlgHom.id ℂ _) ρ t → t = 0) ∧
      (∀ t, IsIntertwiner (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep
        ρ (StarAlgHom.id ℂ _) t → t = 0) ∧
      ∀ w, ρ ≠ innerEnd (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep w := by
  classical
  obtain ⟨ρ, hsec, hinv, -, N, hN⟩ := exists_chargedSector hd h2 θ₀
  have hmain : ∀ t : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T),
      (∀ x : ringAux hd h2 θ₀, t * (x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) =
        (ρ x : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) * t) → t = 0 := by
    intro t ht
    refine eq_zero_of_sign_anticommute h2 (N := N) fun n hn v => ?_
    let x : ringAux hd h2 θ₀ :=
      ⟨ringRep (signAt (hubSite n) (h2 _)), apply_mem_auxiliaryAlgebra _ _ θ₀ _⟩
    have h1 := congrArg (fun f : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T) => f v)
      (ht x)
    rw [hN n hn x rfl] at h1
    exact h1
  have hid : ∀ t, IsIntertwiner (isQuasiLocalAlgebra_ringEmbed hd h2) ringRep
      (StarAlgHom.id ℂ _) ρ t → t = 0 := fun t ht =>
    Subtype.ext (hmain t fun x => congrArg Subtype.val (ht x))
  refine ⟨ρ, hsec, hinv, hmain, hid, fun t ht => ?_, fun w hw => ?_⟩
  · have := hid (star t) fun x => by
      have h := congrArg star (ht (star x))
      simpa only [map_star, star_mul, star_star, StarAlgHom.coe_id, id_eq] using h.symm
    simpa using congrArg star this
  · have hw0 := hid (w : ringAux hd h2 θ₀) fun x => by
      rw [hw, innerEnd_apply, StarAlgHom.coe_id, id_eq, mul_assoc _ (star _),
        Unitary.coe_star_mul_self, mul_one]
    let τ : FiniteConfig (localDim T) := ⟨fun s => ⟨0, hd s⟩, by simp⟩
    have h1 := Unitary.coe_star_mul_self w
    rw [hw0, mul_zero] at h1
    have h2' := congrArg (fun f : ringAux hd h2 θ₀ =>
      (f : ConfigSpace (localDim T) →L[ℂ] ConfigSpace (localDim T)) (lp.single 2 τ 1) τ) h1
    simp at h2'

/-- Every site of the semion model has a state. -/
theorem one_le_localDim_semionTheory (s : Site) : 1 ≤ localDim FusionTheory.semion s := by
  rcases s with e | x
  · exact Fintype.card_pos_iff.2 ⟨(1 : ℤˣ)⟩
  · exact Fintype.card_pos_iff.2
      ⟨⟨FusionTheory.semion.one, 1, 1, FusionTheory.semion.unitL 1⟩⟩

/-- An edge of the semion model has two states. -/
theorem localDim_semionTheory_ringSite (c : ℤ × ℤ) :
    localDim FusionTheory.semion (ringSite c) = 2 :=
  (Fintype.card_congr (Equiv.refl ℤˣ)).trans Fintype.card_units_int

/-- The semion model has a quasi-local algebra, a representation and, for each forbidden
direction, a sector that no intertwiner joins to the identity. -/
theorem exists_semion_sector_disjoint_vacuum (θ₀ : ℝ) :
    ∃ ρ : ringAux one_le_localDim_semionTheory localDim_semionTheory_ringSite θ₀ →⋆ₐ[ℂ]
        ringAux one_le_localDim_semionTheory localDim_semionTheory_ringSite θ₀,
      IsSector (isQuasiLocalAlgebra_ringEmbed one_le_localDim_semionTheory
        localDim_semionTheory_ringSite) ringRep ρ ∧
      ∀ t, IsIntertwiner (isQuasiLocalAlgebra_ringEmbed one_le_localDim_semionTheory
        localDim_semionTheory_ringSite) ringRep (StarAlgHom.id ℂ _) ρ t → t = 0 := by
  obtain ⟨ρ, hsec, -, -, hid, -⟩ :=
    exists_sector_disjoint_vacuum one_le_localDim_semionTheory localDim_semionTheory_ringSite θ₀
  exact ⟨ρ, hsec, hid⟩

end HigherFusion.WalkerWang
