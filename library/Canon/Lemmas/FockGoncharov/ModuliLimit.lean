/-
Limits of framed local systems in their moduli space.
-/
import Canon.Lemmas.FockGoncharov.Atlas.LimitSystem
import Canon.Lemmas.FockGoncharov.MovedSystem
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Limits of framed local systems

Convergence of framed local systems is a property of isomorphism classes.  A sequence can have
several limits, since changes of trivialisation may run to infinity; a subsequence of them then
converges, after rescaling, to a singular matrix that intertwines the monodromies of the limits.  So
a limit with irreducible monodromy is the only one.

## Main statements

* `FockGoncharov.FramedLocalSystem.IsLimit.of_isIsomorphic`: limits pass to isomorphic systems.
* `FockGoncharov.FramedLocalSystem.IsLimit.isIsomorphic`: limits with irreducible monodromy are
  unique.
* `FockGoncharov.FramedLocalSystem.IsLimit.isIsomorphic_of_forall`: systems isomorphic to one system
  converge to no other with irreducible monodromy.
-/

open Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {m : ℕ}

/-! ### Limits in quotients of `GL_m(ℂ)` -/

/-- A convergent sequence of cosets in `GL_m(ℂ)` comes from a convergent sequence of matrices. -/
theorem exists_tendsto_coset {H : Subgroup (GL (Fin m) ℂ)} {a : ℕ → GL (Fin m) ℂ ⧸ H}
    {g : GL (Fin m) ℂ} (h : Tendsto a atTop (𝓝 (g : GL (Fin m) ℂ ⧸ H))) :
    ∃ g' : ℕ → GL (Fin m) ℂ, (∀ᶠ k in atTop, (g' k : GL (Fin m) ℂ ⧸ H) = a k) ∧
      Tendsto g' atTop (𝓝 g) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℂ))
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  have : FirstCountableTopology (GL (Fin m) ℂ) :=
    Units.isInducing_embedProduct.firstCountableTopology
  exact LowerHemicontinuousAt.exists_seq_tendsto (isOpenMap_iff_lowerHemicontinuous.1
    (QuotientGroup.isOpenMap_coe (N := H)) _) h rfl

/-- Limits in `PGL_m(ℂ)` are unique. -/
theorem t2Space_projGenLinGroup : T2Space (GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) := by
  have hT : T2Space (GL (Fin m) ℂ) := Units.isEmbedding_embedProduct.t2Space
  have : IsClosed ((Subgroup.center (GL (Fin m) ℂ)) : Set (GL (Fin m) ℂ)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  infer_instance

/-- Limits of complex flags are unique. -/
theorem t2Space_flag : T2Space (Flag ℂ m) := by
  have : IsClosed ((HigherTeichmuller.borelUpper m ℂ) : Set (GL (Fin m) ℂ)) := by
    have : ((HigherTeichmuller.borelUpper m ℂ) : Set (GL (Fin m) ℂ)) =
        (Units.val : GL (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) ⁻¹'
          ⋂ (i : Fin m) (j : Fin m) (_ : j < i), {A | A i j = 0} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun e i j hij => e hij, fun e i j hij => e i j hij⟩
    rw [this]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const).preimage Units.continuous_val
  infer_instance

/-- The entries of two matrices of one class in `PGL_m(ℂ)` are proportional. -/
theorem mul_eq_mul_of_mk_eq {g h : GL (Fin m) ℂ} (e : ProjGenLinGroup.mk g = ProjGenLinGroup.mk h)
    (i j r s : Fin m) : (g : Matrix (Fin m) (Fin m) ℂ) i j * (h : Matrix (Fin m) (Fin m) ℂ) r s =
      (g : Matrix (Fin m) (Fin m) ℂ) r s * (h : Matrix (Fin m) (Fin m) ℂ) i j := by
  obtain ⟨c, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 e
  simp
  ring

/-- A matrix with entries proportional to those of a non-zero one is a multiple of it. -/
theorem exists_smul_eq_of_mul_eq {A B : Matrix (Fin m) (Fin m) ℂ} (hB : B ≠ 0)
    (h : ∀ i j r s, A i j * B r s = A r s * B i j) : ∃ c : ℂ, A = c • B := by
  obtain ⟨r, s, hrs⟩ : ∃ r s, B r s ≠ 0 := by
    by_contra! hc
    exact hB (ext hc)
  refine ⟨A r s / B r s, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hrs, h]

open scoped Matrix.Norms.Elementwise in
/-- Every sequence in `PGL_m(ℂ)` has a subsequence given by matrices that converge to a non-zero
matrix. -/
theorem exists_subseq_tendsto_matrix (hm : 0 < m) (g : ℕ → PGL(m, ℂ)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → GL (Fin m) ℂ) (N : Matrix (Fin m) (Fin m) ℂ), StrictMono φ ∧
      (∀ k, ProjGenLinGroup.mk (u k) = g (φ k)) ∧ N ≠ 0 ∧
        Tendsto (fun k => (u k : Matrix (Fin m) (Fin m) ℂ)) atTop (𝓝 N) := by
  choose h hh using fun k => ProjGenLinGroup.mk_surjective (g k)
  have := Fin.pos_iff_nonempty.1 hm
  have hpos : ∀ k, 0 < ‖(h k : Matrix (Fin m) (Fin m) ℂ)‖ := fun k => norm_pos_iff.2 (h k).ne_zero
  let c : ℕ → ℂˣ := fun k => Units.mk0 ((‖(h k : Matrix (Fin m) (Fin m) ℂ)‖ : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (hpos k).ne'))
  let v : ℕ → GL (Fin m) ℂ := fun k => GeneralLinearGroup.scalar (Fin m) (c k) * h k
  have hv : ∀ k, (v k : Matrix (Fin m) (Fin m) ℂ) ∈ Metric.sphere 0 1 := fun k => by
    have e : (v k : Matrix (Fin m) (Fin m) ℂ) =
        ((‖(h k : Matrix (Fin m) (Fin m) ℂ)‖ : ℂ)⁻¹) • (h k : Matrix (Fin m) (Fin m) ℂ) := by
      simp [v, c, smul_eq_diagonal_mul]
    rw [mem_sphere_zero_iff_norm, e, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (hpos k).ne']
  have : ProperSpace (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (ProperSpace (Fin m → Fin m → ℂ))
  obtain ⟨N, hN, φ, hφ, hlim⟩ := (isCompact_sphere 0 1).tendsto_subseq hv
  refine ⟨φ, v ∘ φ, N, hφ, fun k => ?_, ?_, hlim⟩
  · rw [Function.comp_apply, ← hh, map_mul, ProjGenLinGroup.mk_scalar, one_mul]
  · rintro rfl
    simp at hN

/-! ### Limits of framed local systems -/

variable {M : Type u} [TopologicalSpace M] {P : Finset M}

namespace FramedLocalSystem

variable {Lseq Lseq' : ℕ → FramedLocalSystem ℂ m P} {L L' : FramedLocalSystem ℂ m P}

/-- **Convergence is a property of isomorphism classes**: it passes to systems isomorphic to the
members and to the limit. -/
theorem IsLimit.of_isIsomorphic (h : IsLimit Lseq L)
    (hseq : ∀ k, (Lseq k).IsIsomorphic (Lseq' k)) (hL : L.IsIsomorphic L') : IsLimit Lseq' L' := by
  obtain ⟨N, hN, ht, hf⟩ := h
  obtain ⟨η, hη⟩ := hL
  refine ⟨fun k => (N k).moved η, fun k => (hseq k).symm.trans ((hN k).trans
    ⟨η, isIsomorphism_moved _ _⟩), fun x y γ => ?_, fun p => ?_⟩
  · show Tendsto (fun k => quotClass (transport ((N k).moved η).localSystem γ)) atTop
      (𝓝 (quotClass (transport L'.localSystem γ)))
    rw [hη.1 x y γ]
    exact (tendsto_const_nhds.mul (ht x y γ)).mul tendsto_const_nhds
  · obtain ⟨U, hU, hflat, hlim⟩ := hf p
    obtain ⟨V, hV, hVη⟩ := mem_comap.1 (hη.2 p)
    refine ⟨U ∩ V, inter_mem hU hV, fun k x y γ hγ => ?_, fun z hz => ?_⟩
    · show η y • (N k).flag p y =
        (η y * transport (N k).localSystem γ * (η x)⁻¹) • η x • (N k).flag p x
      rw [hflat k x y γ fun t => (hγ t).1, smul_smul, smul_smul, inv_mul_cancel_right]
    · rw [show L'.flag p z = η z • L.flag p z from hVη hz.2]
      exact ((continuous_quotient_smul (m := m)).tendsto (quotClass (η z), L.flag p z)).comp
        (tendsto_const_nhds.prodMk_nhds (hlim z hz.1))

/-- **Limits with irreducible monodromy are unique.**  If the monodromy of one limit leaves no
subspace invariant but the trivial ones, every other limit is isomorphic to it.  The points near a
puncture are supposed to be joined by paths near it, as on a surface. -/
theorem IsLimit.isIsomorphic (hm : 0 < m) [PathConnectedSpace ↥((P : Set M)ᶜ)]
    (hP : ∀ p : P, ∀ U ∈ 𝓝 (p : M), ∃ V ∈ 𝓝 (p : M), ∀ x y : ↥((P : Set M)ᶜ),
      (x : M) ∈ V → (y : M) ∈ V → ∃ γ : Path x y, ∀ t, (γ t : M) ∈ U)
    (h : IsLimit Lseq L) (h' : IsLimit Lseq L') (x₀ : ↥((P : Set M)ᶜ))
    (hirr : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ (γ : Path x₀ x₀) (g : GL (Fin m) ℂ),
      ProjGenLinGroup.mk g = transport L.localSystem γ →
        ∀ v ∈ W, (g : Matrix (Fin m) (Fin m) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    L.IsIsomorphic L' := by
  obtain ⟨L₁, hiso₁, ht₁, hf₁⟩ := h
  obtain ⟨L₂, hiso₂, ht₂, hf₂⟩ := h'
  choose η hη using fun k => (hiso₁ k).symm.trans (hiso₂ k)
  obtain ⟨φ, u, N, hφ, hu, hN, hlim⟩ := exists_subseq_tendsto_matrix hm fun k => η k x₀
  have := t2Space_projGenLinGroup (m := m)
  have := t2Space_flag (m := m)
  -- the limit of the changes of trivialisation intertwines the monodromies
  have hint : ∀ (γ : Path x₀ x₀) (A B : GL (Fin m) ℂ),
      ProjGenLinGroup.mk A = transport L.localSystem γ →
      ProjGenLinGroup.mk B = transport L'.localSystem γ → ∃ c : ℂ,
        N * (A : Matrix (Fin m) (Fin m) ℂ) = c • ((B : Matrix (Fin m) (Fin m) ℂ) * N) := by
    intro γ A B hA hB
    obtain ⟨A', hA', hAlim⟩ := exists_tendsto_coset (g := A)
      (a := fun k => quotClass (transport (L₁ k).localSystem γ)) (by
        rw [show (A : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) =
          quotClass (transport L.localSystem γ) from hA]
        exact ht₁ _ _ γ)
    obtain ⟨B', hB', hBlim⟩ := exists_tendsto_coset (g := B)
      (a := fun k => quotClass (transport (L₂ k).localSystem γ)) (by
        rw [show (B : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) =
          quotClass (transport L'.localSystem γ) from hB]
        exact ht₂ _ _ γ)
    have h1 := hlim.mul (((Units.continuous_val.tendsto _).comp hAlim).comp hφ.tendsto_atTop)
    have h2 := (((Units.continuous_val.tendsto _).comp hBlim).comp hφ.tendsto_atTop).mul hlim
    have e1 : ∀ i j, Tendsto (fun k => ((u k : Matrix (Fin m) (Fin m) ℂ) * A' (φ k)) i j) atTop
        (𝓝 ((N * (A : Matrix (Fin m) (Fin m) ℂ)) i j)) := fun i j =>
      ((continuous_id.matrix_elem i j).tendsto _).comp h1
    have e2 : ∀ i j, Tendsto (fun k => ((B' (φ k) : Matrix (Fin m) (Fin m) ℂ) * u k) i j) atTop
        (𝓝 (((B : Matrix (Fin m) (Fin m) ℂ) * N) i j)) := fun i j =>
      ((continuous_id.matrix_elem i j).tendsto _).comp h2
    refine exists_smul_eq_of_mul_eq (fun h0 => hN ?_) fun i j r s => ?_
    · rw [← one_mul N, ← Units.inv_mul B, mul_assoc, h0, mul_zero]
    · refine tendsto_nhds_unique_of_eventuallyEq ((e1 i j).mul (e2 r s)) ((e1 r s).mul (e2 i j)) ?_
      filter_upwards [hφ.tendsto_atTop.eventually hA', hφ.tendsto_atTop.eventually hB'] with k ha hb
      refine mul_eq_mul_of_mk_eq (g := u k * A' (φ k)) (h := B' (φ k) * u k) ?_ i j r s
      rw [map_mul, map_mul, show ProjGenLinGroup.mk (A' (φ k)) = _ from ha,
        show ProjGenLinGroup.mk (B' (φ k)) = _ from hb, hu]
      show η (φ k) x₀ * transport (L₁ (φ k)).localSystem γ =
        transport (L₂ (φ k)).localSystem γ * η (φ k) x₀
      rw [(hη (φ k)).1 x₀ x₀ γ, inv_mul_cancel_right]
  -- it is invertible, as its kernel is invariant
  have hker : LinearMap.ker (Matrix.toLin' N) = ⊥ := by
    refine (hirr _ fun γ g hg v hv => ?_).resolve_right fun htop => hN ?_
    · obtain ⟨B, hB⟩ := ProjGenLinGroup.mk_surjective (transport L'.localSystem γ)
      obtain ⟨c, hc⟩ := hint γ g B hg hB
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, smul_zero]
    · exact (Matrix.toLin' (R := ℂ)).injective (by rw [LinearMap.ker_eq_top.1 htop, map_zero])
  obtain ⟨n, rfl⟩ : IsUnit N := by
    rw [← Matrix.isUnit_toLin'_iff]
    exact (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
  -- so the changes of trivialisation converge at every point
  have hx₀ : Tendsto (fun k => quotClass (η (φ k) x₀)) atTop
      (𝓝 (quotClass (ProjGenLinGroup.mk n))) :=
    (((QuotientGroup.continuous_mk (N := Subgroup.center (GL (Fin m) ℂ))).tendsto n).comp
      (tendsto_units_of_tendsto_val hlim)).congr fun k => congrArg quotClass (hu k)
  let δ : ∀ z, Path x₀ z := fun z => PathConnectedSpace.somePath x₀ z
  let ζ : ↥((P : Set M)ᶜ) → PGL(m, ℂ) := fun z =>
    transport L'.localSystem (δ z) * ProjGenLinGroup.mk n * (transport L.localSystem (δ z))⁻¹
  have hζ : ∀ z, Tendsto (fun k => quotClass (η (φ k) z)) atTop (𝓝 (quotClass (ζ z))) := fun z => by
    have e : ∀ k, η (φ k) z = transport (L₂ (φ k)).localSystem (δ z) * η (φ k) x₀ *
        (transport (L₁ (φ k)).localSystem (δ z))⁻¹ := fun k => by
      rw [(hη (φ k)).1 x₀ z (δ z)]
      group
    simp only [e]
    exact (((ht₂ _ _ (δ z)).comp hφ.tendsto_atTop).mul hx₀).mul
      ((ht₁ _ _ (δ z)).comp hφ.tendsto_atTop).inv
  refine ⟨ζ, fun x y γ => ?_, fun p => ?_⟩
  · refine tendsto_nhds_unique (f := fun k => quotClass (transport (L₂ (φ k)).localSystem γ))
      (l := atTop) ((ht₂ _ _ γ).comp hφ.tendsto_atTop) ?_
    have e : ∀ k, quotClass (transport (L₂ (φ k)).localSystem γ) = quotClass (η (φ k) y) *
        quotClass (transport (L₁ (φ k)).localSystem γ) * (quotClass (η (φ k) x))⁻¹ := fun k =>
      congrArg quotClass ((hη (φ k)).1 x y γ)
    simp only [e]
    exact ((hζ y).mul ((ht₁ _ _ γ).comp hφ.tendsto_atTop)).mul (hζ x).inv
  · obtain ⟨U₁, hU₁, hflat₁, hlim₁⟩ := hf₁ p
    obtain ⟨U₂, hU₂, hflat₂, hlim₂⟩ := hf₂ p
    obtain ⟨V, hV, hVU⟩ := hP p _ (inter_mem hU₁ hU₂)
    rcases eq_or_neBot (comap (Subtype.val : ↥((P : Set M)ᶜ) → M) (𝓝 (p : M))) with hbot | hbot
    · rw [hbot]
      exact eventually_bot
    filter_upwards [preimage_mem_comap (inter_mem hV (inter_mem hU₁ hU₂))] with z hz
    refine tendsto_nhds_unique ((hlim₂ z hz.2.2).comp hφ.tendsto_atTop) ?_
    have e : ∀ k, (L₂ k).flag p z = η k z • (L₁ k).flag p z := fun k => by
      obtain ⟨w, hw, hwV⟩ := (((hη k).2 p).and (preimage_mem_comap hV)).exists
      obtain ⟨γ, hγ⟩ := hVU w z hwV hz.1
      rw [hflat₂ k w z γ fun t => (hγ t).2, hflat₁ k w z γ fun t => (hγ t).1, hw,
        (hη k).1 w z γ, smul_smul, smul_smul, inv_mul_cancel_right]
    exact (((continuous_quotient_smul (m := m)).tendsto (quotClass (ζ z), L.flag p z)).comp
      ((hζ z).prodMk_nhds ((hlim₁ z hz.2.1).comp hφ.tendsto_atTop))).congr fun k => (e (φ k)).symm

/-- **Systems isomorphic to one system with irreducible monodromy converge to no other.**  Without
irreducibility this fails: unipotent transformations other than the identity are all conjugate, and
they can tend to the identity. -/
theorem IsLimit.isIsomorphic_of_forall (hm : 0 < m) [PathConnectedSpace ↥((P : Set M)ᶜ)]
    (hP : ∀ p : P, ∀ U ∈ 𝓝 (p : M), ∃ V ∈ 𝓝 (p : M), ∀ x y : ↥((P : Set M)ᶜ),
      (x : M) ∈ V → (y : M) ∈ V → ∃ γ : Path x y, ∀ t, (γ t : M) ∈ U)
    (h : IsLimit Lseq L) (hseq : ∀ k, L'.IsIsomorphic (Lseq k)) (x₀ : ↥((P : Set M)ᶜ))
    (hirr : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ (γ : Path x₀ x₀) (g : GL (Fin m) ℂ),
      ProjGenLinGroup.mk g = transport L'.localSystem γ →
        ∀ v ∈ W, (g : Matrix (Fin m) (Fin m) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    L'.IsIsomorphic L := by
  have hc : IsLimit (fun _ => L') L' :=
    isLimit_of_tendsto (fun _ _ _ => tendsto_const_nhds) fun p =>
      let ⟨U, hU, hflat⟩ := L'.flag_flat p
      ⟨U, hU, fun _ => hflat, fun _ _ => tendsto_const_nhds⟩
  exact (hc.of_isIsomorphic hseq (.refl L')).isIsomorphic hm hP h x₀ hirr

end FramedLocalSystem

end FockGoncharov
