/-
The chains of reduced block homology and their dimensions.
-/
import Canon.Lemmas.FoamCategories.KRSS.BlockFinite
import Canon.Lemmas.Soergel.EulerPoincare
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The chains of reduced block homology

Over a field, the reduced block homology of a complex is the homology of the complex whose term of
tridegree `(a, j, b)` is the invariant classes of that tridegree modulo those that are multiples
of the first variable.  Its dimensions and those of these chains have the same alternating sums
over the homological degree, and the latter are additive in decompositions of graded bimodules.

## Main definitions

* `FurtherTheory.KRSSEuler.blockChains`, `FurtherTheory.KRSSEuler.chainDim`: the chains and the
  dimensions of their quotients.

## Main results

* `FurtherTheory.KRSSEuler.sum_finrank_reducedBlockHomology`: the Euler–Poincaré principle.
* `FurtherTheory.KRSSEuler.chainDim_grSum`: additivity.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers FoamCat Module

variable {k : Type} [Field k] {n : ℕ}

section Chains

variable (M : BimoduleComplex k n) (r : ℕ)

/-- The invariant classes of the block in one tridegree. -/
def blockChains (a j b : ℤ) : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  M.hochschildPiece (outsideBlock n r) a j b ⊓ blockInvariants M r

/-- The dimension of the invariant classes of a tridegree modulo those among them that are
multiples of the first variable. -/
def chainDim (a j b : ℤ) : ℤ :=
  (finrank k (blockChains M r a j b) : ℤ) -
    finrank k ↥(blockChains M r a j b ⊓ blockMultiples M r)

/-- The differential on the chains, modulo the multiples of the first variable. -/
def chainMap (a j b : ℤ) : ↥(blockChains M r a j b) →ₗ[k]
    M.HochschildTotal (outsideBlock n r) ⧸ blockMultiples M r :=
  (blockMultiples M r).mkQ ∘ₗ M.hochschildDifferential (outsideBlock n r) ∘ₗ
    (blockChains M r a j b).subtype

/-- The rank of the differential on the chains modulo the multiples. -/
def chainRank (a j b : ℤ) : ℤ :=
  finrank k (LinearMap.range (chainMap M r a j b))

variable {M r}

/-- The classes of a tridegree in which the complex is finite-dimensional are. -/
theorem finite_hochschildPiece {a j b : ℤ} (S : Finset (Fin n))
    (h : Module.Finite k (M.piece (a + 2 * j) b)) :
    Module.Finite k (M.hochschildPiece S a j b) := by
  let f : ↥(M.koszulPiece S a j b) →ₗ[k]
      ({I : Finset (Fin n) // I ⊆ S} → ↥(M.piece (a + 2 * j) b)) :=
    LinearMap.pi fun I => LinearMap.codRestrict (M.piece (a + 2 * j) b)
      (LinearMap.proj I ∘ₗ (M.koszulPiece S a j b).subtype)
      fun φ => ((mem_koszulPiece _ _).mp φ.2 I).1
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (funext fun I => congrArg Subtype.val (congrFun hxy I))
  have : Module.Finite k (M.koszulPiece S a j b) := Module.Finite.of_injective f hf
  have : Module.Finite k
      ↥((M.koszulPiece S a j b).submoduleOf (LinearMap.ker (M.koszulOn S))) :=
    Module.Finite.of_injective
      (LinearMap.codRestrict (M.koszulPiece S a j b)
        ((LinearMap.ker (M.koszulOn S)).subtype ∘ₗ
          ((M.koszulPiece S a j b).submoduleOf (LinearMap.ker (M.koszulOn S))).subtype)
        fun x => x.2)
      fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
  exact Module.Finite.map _ _

/-- The chains of a tridegree in which the complex is finite-dimensional are. -/
theorem finite_blockChains {a j b : ℤ} (h : Module.Finite k (M.piece (a + 2 * j) b)) :
    Module.Finite k (blockChains M r a j b) :=
  have := finite_hochschildPiece (outsideBlock n r) h
  Submodule.finiteDimensional_of_le inf_le_left

/-- The classes of a tridegree in which the complex vanishes are zero. -/
theorem blockChains_eq_bot {a j b : ℤ} (h : M.piece (a + 2 * j) b = ⊥) :
    blockChains M r a j b = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := hz.1
  have hv0 : v = 0 := Subtype.ext (funext fun I => by
    have := ((mem_koszulPiece _ _).mp hv I).1
    rwa [h, Submodule.mem_bot] at this)
  rw [hv0]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- The classes of a Hochschild degree that is negative or exceeds the number of strands are
zero. -/
theorem blockChains_eq_bot_of_degree {a j b : ℤ} (h : j < 0 ∨ (n : ℤ) < j) :
    blockChains M r a j b = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := hz.1
  have hv0 : v = 0 := Subtype.ext (funext fun I => by
    refine ((mem_koszulPiece _ _).mp hv I).2 fun hI => ?_
    have : I.1.card ≤ n := by simpa using Finset.card_le_univ I.1
    omega)
  rw [hv0]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- The dimension of the chains vanishes with the chains. -/
theorem chainDim_eq_zero {a j b : ℤ} (h : blockChains M r a j b = ⊥) :
    chainDim M r a j b = 0 := by
  rw [chainDim, h, bot_inf_eq, finrank_bot, Nat.cast_zero, sub_zero]

/-- The rank of the differential vanishes with its source. -/
theorem chainRank_eq_zero {a j b : ℤ} (h : blockChains M r a j b = ⊥) :
    chainRank M r a j b = 0 := by
  have h0 : chainMap M r a j b = 0 := LinearMap.ext fun x => by
    have hx : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp (h ▸ x.2 : x.1 ∈ (⊥ : Submodule k _)))
    rw [hx, map_zero, map_zero]
  rw [chainRank, h0, LinearMap.range_zero, finrank_bot, Nat.cast_zero]

/-- The differential carries chains to chains. -/
theorem hochschildDifferential_mem_blockChains {a j b : ℤ}
    {z : M.HochschildTotal (outsideBlock n r)} (hz : z ∈ blockChains M r a j b) :
    M.hochschildDifferential (outsideBlock n r) z ∈ blockChains M r a j (b + 1) :=
  ⟨M.hochschildDifferential_mem_hochschildPiece (outsideBlock n r) hz.1,
    blockInvariants_map_le r (mem_biHom_of_mem_biCentralizer (d_mem_biCentralizer M))
      ⟨z, hz.2, (LinearMap.congr_fun
        (hochschildHom_eq_hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩) z)⟩⟩

/-- **The dimension of the homology.**  The dimension of the reduced block homology of a tridegree
and the ranks of the differentials out of and into it add up to the dimension of the chains. -/
theorem finrank_reducedBlockHomology_add {a j b : ℤ}
    (h : Module.Finite k (M.piece (a + 2 * j) b)) :
    (finrank k (ReducedBlockHomology M r a j b) : ℤ) + chainRank M r a j b +
      chainRank M r a j (b - 1) = chainDim M r a j b := by
  have := finite_blockChains (r := r) h
  set C := blockChains M r a j b
  set d := M.hochschildDifferential (outsideBlock n r)
  set W := (blockChains M r a j (b - 1)).map d ⊔ (C ⊓ blockMultiples M r) with hW
  have hZ : blockCycles M r a j b = C ⊓ (blockMultiples M r).comap d := rfl
  have hdC : (blockChains M r a j (b - 1)).map d ≤ C := by
    rintro _ ⟨x, hx, rfl⟩
    have := hochschildDifferential_mem_blockChains hx
    rwa [sub_add_cancel] at this
  have hWC : W ≤ C := sup_le hdC inf_le_left
  have hdM : ∀ x ∈ blockMultiples M r, d x ∈ blockMultiples M r := fun x hx =>
    blockMultiples_map_le r (mem_biHom_of_mem_biCentralizer (d_mem_biCentralizer M))
      ⟨x, hx, LinearMap.congr_fun
        (hochschildHom_eq_hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩) x⟩
  -- the boundaries among the cycles
  have hB : blockBoundaries M r ⊓ blockCycles M r a j b = W := by
    apply le_antisymm
    · rintro x ⟨hxB, hxC, -⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hxB
      have hp : blockProj M r (a, j, b) (d u + y) = d u + y :=
        Internal.proj_of_mem
          (fun e : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) e.1 e.2.1 e.2.2) _ hxC.1
      have hdp := blockProj_hochschildDifferential (r := r) (a, j, b - 1) u
      simp only [sub_add_cancel] at hdp
      rw [map_add, hdp] at hp
      rw [← hp]
      refine Submodule.add_mem_sup ⟨_, ⟨Internal.proj_mem
        (fun e : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) e.1 e.2.1 e.2.2) _
          (a, j, b - 1) u, blockProj_mem_blockInvariants _ hu⟩, rfl⟩
        ⟨⟨Internal.proj_mem
          (fun e : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) e.1 e.2.1 e.2.2) _ (a, j, b) y,
          blockProj_mem_blockInvariants _ ?_⟩, blockProj_mem_blockMultiples _ hy⟩
      have h1 : d u + y - d u ∈ blockInvariants M r := sub_mem hxC.2 (blockInvariants_map_le r
        (mem_biHom_of_mem_biCentralizer (d_mem_biCentralizer M))
        ⟨u, hu, LinearMap.congr_fun
          (hochschildHom_eq_hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩) u⟩)
      rwa [show d u + y - d u = y by abel] at h1
    · refine le_inf (sup_le ?_ fun x hx => Submodule.mem_sup_right hx.2) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact Submodule.mem_sup_left ⟨x, hx.2, rfl⟩
      · rw [hZ]
        refine le_inf hWC (sup_le ?_ fun x hx => hdM x hx.2)
        rintro _ ⟨x, -, rfl⟩
        have hdd : d (d x) = 0 := by
          change (M.hochschildEnd (outsideBlock n r) ⟨M.d, d_mem_biCentralizer M⟩ *
            M.hochschildEnd (outsideBlock n r) ⟨M.d, d_mem_biCentralizer M⟩) x = 0
          rw [← map_mul, show ((⟨M.d, d_mem_biCentralizer M⟩ : M.biCentralizer) *
            ⟨M.d, d_mem_biCentralizer M⟩) = 0 from Subtype.ext M.d_comp_d, map_zero]
          rfl
        change d (d x) ∈ blockMultiples M r
        rw [hdd]
        exact zero_mem _
  have hfinZ : Module.Finite k (blockCycles M r a j b) :=
    Submodule.finiteDimensional_of_le (hZ ▸ inf_le_left : blockCycles M r a j b ≤ C)
  -- the homology
  have h1 : finrank k (ReducedBlockHomology M r a j b) + finrank k W =
      finrank k (blockCycles M r a j b) := by
    have hsub : (blockBoundaries M r).submoduleOf (blockCycles M r a j b) =
        W.submoduleOf (blockCycles M r a j b) := by
      rw [← hB]
      ext x
      simp [Submodule.submoduleOf]
    have h := Submodule.finrank_quotient_add_finrank
      ((blockBoundaries M r).submoduleOf (blockCycles M r a j b))
    have e : finrank k (↥(blockCycles M r a j b) ⧸
        (blockBoundaries M r).submoduleOf (blockCycles M r a j b)) =
          finrank k (ReducedBlockHomology M r a j b) := rfl
    rw [← (Submodule.submoduleOfEquivOfLe
        (hB ▸ inf_le_right : W ≤ blockCycles M r a j b)).finrank_eq,
      ← hsub, ← e]
    exact h
  -- the cycles
  have h2 : finrank k (blockCycles M r a j b) + finrank k (LinearMap.range (chainMap M r a j b)) =
      finrank k C := by
    have hk : LinearMap.ker (chainMap M r a j b) = (blockCycles M r a j b).submoduleOf C := by
      ext x
      simp only [LinearMap.mem_ker, chainMap, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, hZ, Submodule.mem_inf]
      exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
    rw [← LinearMap.finrank_range_add_finrank_ker (chainMap M r a j b), hk,
      (Submodule.submoduleOfEquivOfLe (hZ ▸ inf_le_left)).finrank_eq, add_comm]
  -- the boundaries
  have hfinW : Module.Finite k W := Submodule.finiteDimensional_of_le hWC
  have h3 : finrank k W = finrank k (LinearMap.range (chainMap M r a j (b - 1))) +
      finrank k ↥(C ⊓ blockMultiples M r) := by
    let π : ↥W →ₗ[k] M.HochschildTotal (outsideBlock n r) ⧸ blockMultiples M r :=
      (blockMultiples M r).mkQ ∘ₗ W.subtype
    rw [← LinearMap.finrank_range_add_finrank_ker π]
    congr 1
    · have hr : LinearMap.range π = LinearMap.range (chainMap M r a j (b - 1)) := by
        simp only [π, chainMap, LinearMap.range_comp, Submodule.range_subtype, hW,
          Submodule.map_sup]
        refine sup_eq_left.mpr (le_trans ?_ bot_le)
        rintro _ ⟨y, hy, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr hy.2
      rw [hr]
    · have hk : LinearMap.ker π = (C ⊓ blockMultiples M r).submoduleOf W := by
        ext x
        simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
          Submodule.subtype_apply, Submodule.mem_inf]
        exact ⟨fun hx => ⟨hWC x.2, hx⟩, fun hx => hx.2⟩
      rw [hk, (Submodule.submoduleOfEquivOfLe le_sup_right).finrank_eq]
  have e1 : finrank k (blockChains M r a j b) = finrank k C := rfl
  have e2 : finrank k ↥(blockChains M r a j b ⊓ blockMultiples M r) =
    finrank k ↥(C ⊓ blockMultiples M r) := rfl
  rw [chainDim, chainRank, chainRank, e1, e2]
  omega

/-- A tridegree in which the complex vanishes has no homology. -/
theorem finrank_reducedBlockHomology_eq_zero {a j b : ℤ} (h : blockChains M r a j b = ⊥) :
    finrank k (ReducedBlockHomology M r a j b) = 0 := by
  have hb : blockCycles M r a j b = ⊥ := eq_bot_iff.mpr fun x hx => h ▸ hx.1
  have : Subsingleton ↥(blockCycles M r a j b) := hb ▸ inferInstance
  have : Subsingleton (ReducedBlockHomology M r a j b) :=
    (Submodule.mkQ_surjective ((blockBoundaries M r).submoduleOf
      (blockCycles M r a j b))).subsingleton
  exact finrank_zero_of_subsingleton

/-- **The Euler–Poincaré principle.**  The alternating sum over the homological degree of the
dimensions of the reduced block homology is that of the dimensions of the chains. -/
theorem sum_finrank_reducedBlockHomology (a j c : ℤ)
    (hfin : ∀ b, Module.Finite k (M.piece (a + 2 * j) b))
    (hbot : ∀ b, (b < -c ∨ c < b) → M.piece (a + 2 * j) b = ⊥) :
    ∑ b ∈ Finset.Icc (-c) c,
        (b.negOnePow : ℤ) * (finrank k (ReducedBlockHomology M r a j b) : ℤ) =
      ∑ b ∈ Finset.Icc (-c) c, (b.negOnePow : ℤ) * chainDim M r a j b := by
  rcases lt_or_ge c (-c - 1) with hc | hc
  · rw [Finset.Icc_eq_empty (by omega : ¬ (-c ≤ c))]
    simp
  have key : ∀ b : ℤ, (b.negOnePow : ℤ) * chainDim M r a j b -
      (b.negOnePow : ℤ) * (finrank k (ReducedBlockHomology M r a j b) : ℤ) =
      (b.negOnePow : ℤ) * chainRank M r a j b -
        ((b - 1).negOnePow : ℤ) * chainRank M r a j (b - 1) := by
    intro b
    have hs : (((b - 1).negOnePow : ℤˣ) : ℤ) = -((b.negOnePow : ℤˣ) : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]
      simp
    rw [hs, ← finrank_reducedBlockHomology_add (hfin b)]
    ring
  have h1 : chainRank M r a j c = 0 := by
    have h0 : chainMap M r a j c = 0 := LinearMap.ext fun x => by
      have hd := hochschildDifferential_mem_blockChains x.2
      rw [blockChains_eq_bot (hbot (c + 1) (Or.inr (by omega))), Submodule.mem_bot] at hd
      change Submodule.Quotient.mk _ = (0 : M.HochschildTotal _ ⧸ blockMultiples M r)
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hd]
      rfl
    rw [chainRank, h0, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have h2 : chainRank M r a j (-c - 1) = 0 :=
    chainRank_eq_zero (blockChains_eq_bot (hbot _ (Or.inl (by omega))))
  have hsum : ∑ b ∈ Finset.Icc (-c) c, ((b.negOnePow : ℤ) * chainDim M r a j b -
      (b.negOnePow : ℤ) * (finrank k (ReducedBlockHomology M r a j b) : ℤ)) = 0 := by
    rw [Finset.sum_congr rfl fun b _ => key b,
      sum_Icc_sub_pred (fun b => (b.negOnePow : ℤ) * chainRank M r a j b) (-c) c (by omega),
      h1, h2]
    simp
  rw [Finset.sum_sub_distrib] at hsum
  exact (sub_eq_zero.mp hsum).symm

end Chains

section Additive

variable {X A B : BimoduleComplex k n} {s u s' u' : ℤ} (S : GrSum X A B s u s' u')

/-- The inclusion of the first summand. -/
def inlHom : A.carrier →ₗ[k] X.carrier :=
  S.e.symm.toLinearMap ∘ₗ LinearMap.inl k A.carrier B.carrier

/-- The inclusion of the second summand. -/
def inrHom : B.carrier →ₗ[k] X.carrier :=
  S.e.symm.toLinearMap ∘ₗ LinearMap.inr k A.carrier B.carrier

/-- The projection on the first summand is a map of graded bimodules. -/
theorem isBimodHom_fstₗ : IsBimodHom X A s u S.fstₗ :=
  ⟨S.fstₗ_xl, S.fstₗ_xr, fun p q x hx => ((S.mem_iff p q x).mp hx).1⟩

/-- The projection on the second summand is a map of graded bimodules. -/
theorem isBimodHom_sndₗ : IsBimodHom X B s' u' S.sndₗ :=
  ⟨S.sndₗ_xl, S.sndₗ_xr, fun p q x hx => ((S.mem_iff p q x).mp hx).2⟩

/-- The inclusion of the first summand is a map of graded bimodules. -/
theorem isBimodHom_inlHom : IsBimodHom A X (-s) (-u) (inlHom S) :=
  ⟨fun i x => S.symm_xl_inl i x, fun i x => S.symm_xr_inl i x, fun p q x hx => by
    rw [inlHom, LinearMap.comp_apply, S.mem]
    simp only [LinearEquiv.coe_coe, LinearMap.inl_apply, LinearEquiv.apply_symm_apply, zero_mem,
      and_true]
    rwa [show p + -s + s = p by ring, show q + -u + u = q by ring]⟩

/-- The inclusion of the second summand is a map of graded bimodules. -/
theorem isBimodHom_inrHom : IsBimodHom B X (-s') (-u') (inrHom S) :=
  ⟨fun i x => S.symm_xl_inr i x, fun i x => S.symm_xr_inr i x, fun p q x hx => by
    rw [inrHom, LinearMap.comp_apply, S.mem]
    simp only [LinearEquiv.coe_coe, LinearMap.inr_apply, LinearEquiv.apply_symm_apply, zero_mem,
      true_and]
    rwa [show p + -s' + s' = p by ring, show q + -u' + u' = q by ring]⟩

variable (r : ℕ)

/-- The projection of classes on the first summand. -/
def projA : X.HochschildTotal (outsideBlock n r) →ₗ[k] A.HochschildTotal (outsideBlock n r) :=
  hochschildHom _ X A ⟨S.fstₗ, (isBimodHom_fstₗ S).mem_biHom⟩

/-- The projection of classes on the second summand. -/
def projB : X.HochschildTotal (outsideBlock n r) →ₗ[k] B.HochschildTotal (outsideBlock n r) :=
  hochschildHom _ X B ⟨S.sndₗ, (isBimodHom_sndₗ S).mem_biHom⟩

/-- The inclusion of classes of the first summand. -/
def inclA : A.HochschildTotal (outsideBlock n r) →ₗ[k] X.HochschildTotal (outsideBlock n r) :=
  hochschildHom _ A X ⟨inlHom S, (isBimodHom_inlHom S).mem_biHom⟩

/-- The inclusion of classes of the second summand. -/
def inclB : B.HochschildTotal (outsideBlock n r) →ₗ[k] X.HochschildTotal (outsideBlock n r) :=
  hochschildHom _ B X ⟨inrHom S, (isBimodHom_inrHom S).mem_biHom⟩

/-- The submodules that the inclusions and projections respect decompose. -/
theorem finrank_eq_add_of_mapsTo {W : Submodule k (X.HochschildTotal (outsideBlock n r))}
    {U : Submodule k (A.HochschildTotal (outsideBlock n r))}
    {V : Submodule k (B.HochschildTotal (outsideBlock n r))}
    [Module.Finite k U] [Module.Finite k V] (hpA : W.map (projA S r) ≤ U)
    (hpB : W.map (projB S r) ≤ V) (hiA : U.map (inclA S r) ≤ W) (hiB : V.map (inclB S r) ≤ W) :
    finrank k W = finrank k U + finrank k V := by
  have e1 : ∀ z, projA S r (inclA S r z) = z := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => by
      simp [inlHom, GrSum.fstₗ, componentwiseHom_apply]))
  have e2 : ∀ z, projB S r (inclB S r z) = z := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => by
      simp [inrHom, GrSum.sndₗ, componentwiseHom_apply]))
  have e3 : ∀ z, projA S r (inclB S r z) = 0 := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))).trans
      (Submodule.Quotient.mk_zero _)
    simp [inrHom, GrSum.fstₗ, componentwiseHom_apply]
  have e4 : ∀ z, projB S r (inclA S r z) = 0 := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))).trans
      (Submodule.Quotient.mk_zero _)
    simp [inlHom, GrSum.sndₗ, componentwiseHom_apply]
  have e5 : ∀ z, inclA S r (projA S r z) + inclB S r (projB S r z) = z := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine (Submodule.Quotient.mk_add _).symm.trans
      (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_)))
    show inlHom S (S.fstₗ (v.1 I)) + inrHom S (S.sndₗ (v.1 I)) = v.1 I
    simp [inlHom, inrHom, GrSum.fstₗ, GrSum.sndₗ, ← map_add]
  let e : ↥W ≃ₗ[k] ↥U × ↥V :=
    { toFun := fun w => (⟨projA S r w, hpA ⟨w, w.2, rfl⟩⟩, ⟨projB S r w, hpB ⟨w, w.2, rfl⟩⟩)
      map_add' := fun x y => Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun c x =>
        Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))
      invFun := fun z => ⟨inclA S r z.1 + inclB S r z.2,
        add_mem (hiA ⟨z.1, z.1.2, rfl⟩) (hiB ⟨z.2, z.2.2, rfl⟩)⟩
      left_inv := fun w => Subtype.ext (e5 w)
      right_inv := fun z => Prod.ext (Subtype.ext (by simp [e1, e3]))
        (Subtype.ext (by simp [e2, e4])) }
  rw [e.finrank_eq, Module.finrank_prod]

include S in
/-- **Additivity.**  The dimensions of the chains are additive in decompositions of graded
bimodules. -/
theorem chainDim_grSum {a j b : ℤ} (hA : Module.Finite k (A.piece (a + s + 2 * j) (b + u)))
    (hB : Module.Finite k (B.piece (a + s' + 2 * j) (b + u'))) :
    chainDim X r a j b = chainDim A r (a + s) j (b + u) + chainDim B r (a + s') j (b + u') := by
  have := finite_blockChains (r := r) hA
  have := finite_blockChains (r := r) hB
  have : Module.Finite k ↥(blockChains A r (a + s) j (b + u) ⊓ blockMultiples A r) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have : Module.Finite k ↥(blockChains B r (a + s') j (b + u') ⊓ blockMultiples B r) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hC1 : (blockChains X r a j b).map (projA S r) ≤ blockChains A r (a + s) j (b + u) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hochschildHom_mem_hochschildPiece _ (isBimodHom_fstₗ S) hz.1,
      blockInvariants_map_le r _ ⟨z, hz.2, rfl⟩⟩
  have hC2 : (blockChains X r a j b).map (projB S r) ≤ blockChains B r (a + s') j (b + u') := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hochschildHom_mem_hochschildPiece _ (isBimodHom_sndₗ S) hz.1,
      blockInvariants_map_le r _ ⟨z, hz.2, rfl⟩⟩
  have hC3 : (blockChains A r (a + s) j (b + u)).map (inclA S r) ≤ blockChains X r a j b := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, blockInvariants_map_le r _ ⟨z, hz.2, rfl⟩⟩
    have h := hochschildHom_mem_hochschildPiece _ (isBimodHom_inlHom S) hz.1
    rwa [show a + s + -s = a by ring, show b + u + -u = b by ring] at h
  have hC4 : (blockChains B r (a + s') j (b + u')).map (inclB S r) ≤ blockChains X r a j b := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, blockInvariants_map_le r _ ⟨z, hz.2, rfl⟩⟩
    have h := hochschildHom_mem_hochschildPiece _ (isBimodHom_inrHom S) hz.1
    rwa [show a + s' + -s' = a by ring, show b + u' + -u' = b by ring] at h
  have h1 := finrank_eq_add_of_mapsTo S r hC1 hC2 hC3 hC4
  have h2 := finrank_eq_add_of_mapsTo S r
    (W := blockChains X r a j b ⊓ blockMultiples X r)
    (U := blockChains A r (a + s) j (b + u) ⊓ blockMultiples A r)
    (V := blockChains B r (a + s') j (b + u') ⊓ blockMultiples B r)
    (le_inf ((Submodule.map_mono inf_le_left).trans hC1)
      ((Submodule.map_mono inf_le_right).trans (blockMultiples_map_le r _)))
    (le_inf ((Submodule.map_mono inf_le_left).trans hC2)
      ((Submodule.map_mono inf_le_right).trans (blockMultiples_map_le r _)))
    (le_inf ((Submodule.map_mono inf_le_left).trans hC3)
      ((Submodule.map_mono inf_le_right).trans (blockMultiples_map_le r _)))
    (le_inf ((Submodule.map_mono inf_le_left).trans hC4)
      ((Submodule.map_mono inf_le_right).trans (blockMultiples_map_le r _)))
  simp only [chainDim, h1, h2]
  push_cast
  ring

end Additive

end FurtherTheory.KRSSEuler
