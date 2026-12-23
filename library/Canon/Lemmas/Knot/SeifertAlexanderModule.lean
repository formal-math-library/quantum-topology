/-
The Alexander module of a knot from a Seifert surface.
-/
import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.Alexander.CutAlongCollar
import Canon.Lemmas.Alexander.SeifertPresentation
import Canon.Lemmas.Alexander.SeifertQuotient
import Canon.Lemmas.Alexander.TrivialQuotient
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SeifertCollar
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Lemmas.Knot.SeifertCut
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertPushOffHoms
import Canon.Lemmas.Surface.PlanarLoops
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Knot.SeifertMatrix

/-!
# The Alexander module of a knot from a Seifert surface

Let `F` be a compact smooth surface in `ℝ³` with connected interior, with boundary curve `K` and
unit normal field `ν`, and let `S` be a matrix of its Seifert form with `det (S - Sᵀ) = 1`.  This
file assembles the classical computation of the Alexander module of `K` from `F`:
the matrix `T S - Sᵀ` presents the Alexander module of the complement of `K`
(`Knot.exists_isPresentationMatrix_module_of_surface`), so that its determinant is an order
(`Knot.exists_isOrder_module_of_surface`).

The surface has a two-sided collar `(F \ K) × ℝ` in the complement of `K`
(`Knot.exists_bicollar_real`, from `Knot.exists_bicollar`), so the complement of `K` is obtained
from the complement `U` of the surface by gluing the collar, and its Alexander module is the
quotient of `ℤ[T;T⁻¹] ⊗ H₁(U)` by the relations that identify the two push-offs of every loop of
the surface up to the variable `T` (`Alexander.exists_module_of_cut`).  The linking numbers with
the basis curves of the surface identify the push-offs of the basis curves with the rows of `S`
and `Sᵀ` (`Knot.exists_pushOff_homs`), so that the module is presented by `T S - Sᵀ`
(`Alexander.isPresentationMatrix_of_seifert_presentation`).
-/

open scoped Manifold ContDiff Topology
open LaurentPolynomial Metric Set

namespace Knot

variable {F K : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- An increasing homeomorphism of the real line onto the interval `(-1, 1)` that sends `0` to
`0`. -/
theorem exists_homeomorph_Ioo_strictMono :
    ∃ σ : ℝ ≃ₜ Set.Ioo (-1 : ℝ) 1, (σ 0 : ℝ) = 0 ∧ StrictMono σ := by
  let o := orderIsoIooNegOneOne ℝ
  refine ⟨(Homeomorph.addRight (o.symm ⟨0, by norm_num, by norm_num⟩ : ℝ)).trans o.toHomeomorph,
    ?_, ?_⟩
  · simp
  · intro s t hst
    exact o.strictMono (by simpa using hst)

/-- **A two-sided collar with parameter in the real line.**  The interior `F \ K` of a compact
surface with unit normal field `ν` has an open embedding `Φ` of `(F \ K) × ℝ` into the complement
of `K` that is the inclusion at height `0`, and moves each point `p` along the line through `p`
spanned by `ν p`, by less than `ε₀`, to the positive side at height `1` and to the negative side
at height `-1`. -/
theorem exists_bicollar_real (hK : IsClosed K)
    (hint : ∀ p ∈ F \ K, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ Φ : ↥(F \ K) × ℝ → ↥(Kᶜ), Topology.IsOpenEmbedding Φ ∧
      (∀ p, ((Φ (p, 0) : ↥(Kᶜ)) : EuclideanSpace ℝ (Fin 3)) = p) ∧
      (∀ p, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧
        ((Φ (p, 1) : ↥(Kᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (p : EuclideanSpace ℝ (Fin 3)) + s • ν p) ∧
      ∀ p, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧
        ((Φ (p, -1) : ↥(Kᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (p : EuclideanSpace ℝ (Fin 3)) - s • ν p := by
  obtain ⟨ε, -, hεpos, Φ, hΦ, hΦv⟩ := exists_bicollar hK hint hν hunit ho hε₀
  obtain ⟨σ, hσ0, hσ⟩ := exists_homeomorph_Ioo_strictMono
  have hσ1 : 0 < (σ 1 : ℝ) := by
    have h := hσ (show (0 : ℝ) < 1 by norm_num)
    rw [← Subtype.coe_lt_coe, hσ0] at h
    exact h
  have hσm : (σ (-1) : ℝ) < 0 := by
    have h := hσ (show (-1 : ℝ) < 0 by norm_num)
    rw [← Subtype.coe_lt_coe, hσ0] at h
    exact h
  refine ⟨fun q => Φ (q.1, σ q.2),
    hΦ.comp ((Homeomorph.refl _).prodCongr σ).isOpenEmbedding, fun p => ?_, fun p => ?_,
    fun p => ?_⟩
  · rw [hΦv, hσ0, zero_mul, zero_smul, add_zero]
  · refine ⟨(σ 1 : ℝ) * ε p, mul_pos hσ1 (hεpos p).1, ?_, hΦv p _⟩
    have h1 : (σ 1 : ℝ) < 1 := (σ 1).2.2
    nlinarith [(hεpos p).1, (hεpos p).2]
  · refine ⟨-(σ (-1) : ℝ) * ε p, mul_pos (neg_pos.2 hσm) (hεpos p).1, ?_, ?_⟩
    · have h1 : -1 < (σ (-1) : ℝ) := (σ (-1)).2.1
      nlinarith [(hεpos p).1, (hεpos p).2]
    · rw [hΦv, neg_mul, neg_smul, sub_neg_eq_add]

/-- Every element of an abelianised group, written additively, is the class of an element of
the group. -/
theorem exists_eq_ofMul_abelianizationOf {G : Type*} [Group G]
    (y : Additive (Abelianization G)) :
    ∃ γ : G, y = Additive.ofMul (Abelianization.of γ) := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
  exact ⟨γ, rfl⟩

/-- **A presentation of the Alexander module from a Seifert surface.**  Let `F` be a compact
smooth surface in `ℝ³` of genus `g` with connected interior, with boundary curve `K` and unit normal field `ν`,
and let `S` be a matrix of its Seifert form such that the determinant of `S - Sᵀ` is `1`.
Suppose the group of the complement of `K` has cyclic abelianisation.  Then some surjection of
the group of the complement of `K` onto the integers has the commutator subgroup as its kernel
and an Alexander module that the matrix `T S - Sᵀ` presents. -/
theorem exists_isPresentationMatrix_module_of_surface (hK : IsClosed K) (hKne : K.Nonempty)
    (hF : IsCompact F)
    (hint : ∀ p ∈ F \ K, IsSurfaceAt F p) (hedge : ∀ p ∈ K, IsSurfaceWithEdgeAt F K p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0) (hB : IsPathConnected (F \ K))
    (hcyc : ∀ x : ↥(Kᶜ), IsCyclic (Abelianization (FundamentalGroup ↥(Kᶜ) x)))
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hdet : (S - S.transpose).det = 1) :
    ∃ (x : ↥(Kᶜ)) (n : FundamentalGroup ↥(Kᶜ) x →* Multiplicative ℤ)
      (hn : Function.Surjective n), n.ker = commutator (FundamentalGroup ↥(Kᶜ) x) ∧
        _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module n hn)
          ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) := by
  have hFcl : IsClosed F := hF.isClosed
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ K := fun p =>
    ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl, fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hS
  choose γ hγrep hγb using hb
  have hU : IsPathConnected (cutOpen F K) :=
    isPathConnected_cutOpen hF hint hedge hKne hB.isConnected.isPreconnected
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hUpc : PathConnectedSpace ↥(cutOpen F K) := isPathConnected_iff_pathConnectedSpace.1 hU
  have hBpc : PathConnectedSpace ↥(F \ K) := isPathConnected_iff_pathConnectedSpace.1 hB
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, hℓp, hℓm, hpush⟩ :=
    exists_pushOff_homs hF hint hedge hν hunit ho hU x₀ ⟨u₀, hu₀⟩ a hsm γ hγrep S hSev
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦm⟩ := exists_bicollar_real hK hint hν hunit ho hε₀
  -- the collar leaves the surface off height `0`
  have hoff : ∀ (p : ↥(F \ K)) (t : ℝ), t ≠ 0 → Φ (p, t) ∈ cutOpen F K := by
    intro p t ht hmem
    have hq : ((Φ (p, t) : ↥(Kᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ F \ K := ⟨hmem, (Φ (p, t)).2⟩
    have h1 : Φ (⟨_, hq⟩, 0) = Φ (p, t) := Subtype.ext (hΦ0 _)
    exact ht (congrArg Prod.snd (hΦ.injective h1)).symm
  have hUc : (cutOpen F K)ᶜ = Φ '' {p | p.2 = 0} := by
    ext x
    constructor
    · intro hx
      have hxF : (x : EuclideanSpace ℝ (Fin 3)) ∈ F := not_not.1 hx
      exact ⟨(⟨x, hxF, x.2⟩, 0), rfl, Subtype.ext (hΦ0 _)⟩
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      have ht' : t = 0 := ht
      subst ht'
      intro hx
      exact hx (by rw [hΦ0]; exact p.2.1)
  let ip : C(↥(F \ K), ↥(cutOpen F K)) :=
    ⟨fun p => ⟨Φ (p, 1), hoff p 1 one_ne_zero⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(↥(F \ K), ↥(cutOpen F K)) :=
    ⟨fun p => ⟨Φ (p, -1), hoff p (-1) (by norm_num)⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  obtain ⟨n, hn, hnU, hrelCut, hunivCut⟩ := Alexander.exists_module_of_cut Φ hΦ (cutOpen F K)
    (isOpen_cutOpen hFcl) hU hUc ip im (fun _ => rfl) (fun _ => rfl) ⟨u₀, hu₀⟩
  have hcycI := hcyc u₀
  have hker : n.ker = commutator (FundamentalGroup ↥(Kᶜ) u₀) :=
    MonoidHom.ker_eq_commutator_of_isCyclic_abelianization n hn
  refine ⟨u₀, n, hn, hker, ?_⟩
  -- the map from the first homology of the complement of the surface to the Alexander module
  let jk : FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩ →* n.ker :=
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨u₀, hu₀⟩).codRestrict n.ker hnU
  let κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)) →+
      Alexander.Module n hn :=
    show _ →+ Additive (Abelianization n.ker) from MonoidHom.toAdditive (Abelianization.map jk)
  have hκ : ∀ γ, κ (Additive.ofMul (Abelianization.of γ)) =
      Alexander.Module.mk n hn ⟨_, hnU γ⟩ := fun γ => rfl
  have hp : ∀ i j, ℓ (Ip (b j)) i = S i j := fun i j => by rw [hγb j]; exact hℓp i j
  have hm : ∀ i j, ℓ (Im (b j)) i = S j i := fun i j => by rw [hγb j]; exact hℓm i j
  have huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! G : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M, ∀ h, G (κ h) = f h := by
    intro M _ _ f hf
    have hcond : ∀ (c : C(Circle, ↥(F \ K)))
        (gp gm : FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩),
        FundamentalGroup.RepresentsLoop gp (ip.comp c) →
        FundamentalGroup.RepresentsLoop gm (im.comp c) →
          f (Additive.ofMul (Abelianization.of gm)) =
            (T 1 : ℤ[T;T⁻¹]) • f (Additive.ofMul (Abelianization.of gp)) := by
      intro c gp gm hgp hgm
      obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop x₀ ((inclDiff F K).comp c)
      obtain ⟨h1, h2⟩ := hpush ip im hΦp hΦm c gp gm h hgp hgm hh
      rw [h1, h2]
      exact hf _
    obtain ⟨G, hG, hGu⟩ := hunivCut M f hcond
    refine ⟨G, fun y => ?_, fun G' hG' => hGu G' fun γ => ?_⟩
    · obtain ⟨γ, rfl⟩ := exists_eq_ofMul_abelianizationOf y
      rw [hκ]
      exact hG γ
    · rw [← hκ]
      exact hG' _
  have hD := Alexander.surjective_sub_of_forall_linearMap_eq_zero κ Ip Im huniv
    fun M _ _ hM G => Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator n hn hker hM G
  refine Alexander.isPresentationMatrix_of_seifert_presentation b κ Ip Im ℓ S hp hm
    (Alexander.bijective_of_det_sub_transpose_eq_one b Ip Im ℓ S hp hm hdet hD) ?_ huniv
  intro x
  obtain ⟨h, rfl⟩ := exists_eq_ofMul_abelianizationOf x
  obtain ⟨c, hcpl, hcrep⟩ := hType.exists_representsLoop_isPlanarAt h
  let c' : C(Circle, ↥(F \ K)) :=
    ⟨fun z => ⟨c z, (c z).2, (hplanar _).1 (hcpl z)⟩,
      (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  have hc' : (inclDiff F K).comp c' = c := by
    ext z
    rfl
  obtain ⟨gp, hgp⟩ := FundamentalGroup.exists_representsLoop
    (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (ip.comp c')
  obtain ⟨gm, hgm⟩ := FundamentalGroup.exists_representsLoop
    (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (im.comp c')
  obtain ⟨h1, h2⟩ := hpush ip im hΦp hΦm c' gp gm h hgp hgm (by rw [hc']; exact hcrep)
  rw [← h1, ← h2, hκ, hκ]
  exact hrelCut c' gp gm hgp hgm

/-- **The Alexander module from a Seifert surface.**  Let `F` be a compact smooth surface in
`ℝ³` of genus `g` with connected interior, with boundary curve `K` and unit normal field `ν`,
and let `S` be a matrix of its Seifert form such that the determinant of `S - Sᵀ` is `1`.
Suppose the group of the complement of `K` has cyclic abelianisation.  Then some surjection of
the group of the complement of `K` onto the integers has the commutator subgroup as its kernel
and an Alexander module of which `det (T S - Sᵀ)` is an order. -/
theorem exists_isOrder_module_of_surface (hK : IsClosed K) (hKne : K.Nonempty)
    (hF : IsCompact F)
    (hint : ∀ p ∈ F \ K, IsSurfaceAt F p) (hedge : ∀ p ∈ K, IsSurfaceWithEdgeAt F K p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0) (hB : IsPathConnected (F \ K))
    (hcyc : ∀ x : ↥(Kᶜ), IsCyclic (Abelianization (FundamentalGroup ↥(Kᶜ) x)))
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hdet : (S - S.transpose).det = 1) :
    ∃ (x : ↥(Kᶜ)) (n : FundamentalGroup ↥(Kᶜ) x →* Multiplicative ℤ)
      (hn : Function.Surjective n), n.ker = commutator (FundamentalGroup ↥(Kᶜ) x) ∧
        _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module n hn)
          ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det := by
  obtain ⟨x, n, hn, hker, hP⟩ := exists_isPresentationMatrix_module_of_surface hK hKne hF hint
    hedge hν hunit ho hType hB hcyc hS hdet
  exact ⟨x, n, hn, hker, _root_.Module.isOrder_det_of_isPresentationMatrix _ hP⟩

end Knot

