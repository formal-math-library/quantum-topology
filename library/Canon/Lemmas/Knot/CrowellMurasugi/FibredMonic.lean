/-
A fibred link of the 3-sphere has a Seifert matrix with monic Alexander polynomial.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Knot.SeifertAlexander
import Canon.Lemmas.Alexander.SeifertQuotient
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.LaurentPolynomial.MonicOrder
import Canon.Lemmas.LaurentPolynomial.SeifertAssociated
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.Topology.CircleBundleTransport

/-!
# The Alexander polynomial of a fibred link is monic

Let the link `L` of `ℝ³` be fibred in the 3-sphere.  A fibre closure that misses the pole gives an
oriented surface `F` of `ℝ³`, and a second such fibre lies in the complement `U` of `F`.  The
homomorphism of the group of `L` onto the integers given by `F` is trivial on `U`, so by
exactness of the homotopy sequence of the bundle its kernel is the image of the group of the
second fibre.  The Alexander module is then the image of the first homology of `U`, a finitely
generated abelian group, and the determinant of its presentation by the Seifert matrix of `F`
is monic.

## Main results

* `LaurentPolynomial.isMonic_of_associated_toLaurent`: associates of monic polynomials are monic.
* `Knot.exists_isSeifertMatrix_isMonic_of_isFibred`: a fibred link has a Seifert matrix with
  monic Alexander polynomial.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial Matrix
open LaurentPolynomial Metric Set

noncomputable section

namespace LaurentPolynomial

/-- An associate of the Laurent polynomial of a monic polynomial is nonzero and monic. -/
theorem isMonic_of_associated_toLaurent {g : ℤ[T;T⁻¹]} {f : Polynomial ℤ} (hf : f.Monic)
    (h : Associated g (Polynomial.toLaurent f)) : g ≠ 0 ∧ IsMonic g := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨n, hn⟩ := int_isUnit_iff.1 u.isUnit
  obtain ⟨c, hc, hg⟩ : ∃ c : ℤ, IsUnit c ∧ g = C c * T n * Polynomial.toLaurent f := by
    rcases hn with hn | hn
    · exact ⟨1, isUnit_one, by rw [← hu, hn, map_one, one_mul, mul_comm]⟩
    · exact ⟨-1, isUnit_one.neg, by rw [← hu, hn, map_neg, map_one]; ring⟩
  have hcoeff : ∀ k : ℤ, g.coeff k = c * (Polynomial.toLaurent f).coeff (k - n) := by
    intro k
    rw [hg, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have htop : g.coeff (n + f.natDegree) = c := by
    rw [hcoeff, add_sub_cancel_left, show (Polynomial.toLaurent f).coeff (f.natDegree : ℤ) =
      f.coeff f.natDegree from Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _,
      hf.coeff_natDegree, mul_one]
  refine ⟨fun h => hc.ne_zero ?_, n + f.natDegree, ?_, htop ▸ hc⟩
  · rw [← htop, h]
    rfl
  · refine le_antisymm (Finset.max_le fun k hk => ?_) (Finset.le_max (Finsupp.mem_support_iff.2 ?_))
    · rw [Finsupp.mem_support_iff, hcoeff] at hk
      have hk' : k - n ∈ (Polynomial.toLaurent f).coeff.support :=
        Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk)
      rw [support_coeff_toLaurent, Finset.mem_map] at hk'
      obtain ⟨m, hm, hmk⟩ := hk'
      have h1 := Polynomial.le_natDegree_of_mem_supp m hm
      simp only [Nat.castEmbedding_apply] at hmk
      exact WithBot.coe_le_coe.2 (by omega)
    · rw [htop]
      exact hc.ne_zero

end LaurentPolynomial

namespace Knot

open Bundle

variable {n : ℕ}

/-- For a continuous map on the complement of a link of the 3-sphere, the closure of a fibre without
the link is the fibre. -/
theorem closure_fibre_diff_carrier {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {p : ↥(L.carrierᶜ) → Circle} (hp : Continuous p) (z : Circle) :
    closure (Subtype.val '' (p ⁻¹' {z})) \ L.carrier = Subtype.val '' (p ⁻¹' {z}) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hcl : IsClosed (p ⁻¹' {z}) := isClosed_singleton.preimage hp
    have hmem : (⟨x, hx.2⟩ : ↥(L.carrierᶜ)) ∈ closure (p ⁻¹' {z}) :=
      closure_subtype.2 hx.1
    rw [hcl.closure_eq] at hmem
    exact ⟨_, hmem, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure ⟨x, hx, rfl⟩, x.2⟩

/-- **The kernel of a homomorphism trivial on a fibre.**  A surjection of the group of the total
space onto the integers that is trivial on the loops of a fibre has the image of the group of
the fibre as its kernel. -/
theorem mem_range_of_mem_ker {E : Type*} [TopologicalSpace E] {p : E → Circle}
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) (z : Circle)
    (hconn : IsPathConnected (p ⁻¹' {z})) (a : ↥(p ⁻¹' {z}))
    (φ : FundamentalGroup E a →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (htriv : ∀ β, φ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z}), E)) a β) = 1)
    {α : FundamentalGroup E a} (hα : φ α = 1) :
    α ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z}), E)) a).range := by
  rw [← ker_fundamentalGroup_map_eq_range_map_val hp z a]
  set P := FundamentalGroup.map (⟨p, continuous_of_trivialization hp⟩ : C(E, Circle)) (a : E)
  have hP : Function.Surjective P := surjective_fundamentalGroup_map hp z hconn a
  have hle : P.ker ≤ φ.ker := by
    rw [ker_fundamentalGroup_map_eq_range_map_val hp z a]
    rintro _ ⟨β, rfl⟩
    exact htriv β
  let ψ := P.liftOfSurjective hP ⟨φ, hle⟩
  have hψ : ∀ x, ψ (P x) = φ x := fun x => MonoidHom.liftOfRightInverse_comp_apply ..
  let e := Circle.fundamentalGroupEquiv (p a)
  let θ : ℤ →ₗ[ℤ] ℤ := (MonoidHom.toAdditive (ψ.comp e.symm.toMonoidHom)).toIntLinearMap
  have hθ : Function.Surjective θ := by
    intro m
    obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd m)
    refine ⟨(e (P x)).toAdd, ?_⟩
    show (ψ (e.symm (e (P x)))).toAdd = m
    rw [MulEquiv.symm_apply_apply, hψ, hx]
    rfl
  have hθi := OrzechProperty.injective_of_surjective_endomorphism θ hθ
  rw [MonoidHom.mem_ker]
  apply e.injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  apply hθi
  show (ψ (e.symm (e (P α)))).toAdd = (ψ (e.symm 1)).toAdd
  rw [MulEquiv.symm_apply_apply, hψ, hα, e.symm.map_one, ψ.map_one]

/-- **A fibred link has a Seifert matrix with monic Alexander polynomial.** -/
theorem exists_isSeifertMatrix_isMonic_of_isFibred {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hn : 0 < n) (h : L.toSphere.IsFibred) :
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L S ∧
      S.seifertAlexander ≠ 0 ∧ LaurentPolynomial.IsMonic S.seifertAlexander := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, hp, hsurf⟩ := h
  have hpc := continuous_of_trivialization hp
  have hpole : spherePole ∉ L.toSphere.carrier := fun hm =>
    L.apply_three_ne_one_of_mem_carrier_toSphere hm (by simp [spherePole])
  set z₀ := p ⟨spherePole, hpole⟩
  obtain ⟨z₁, z₂, h10, h20, h12⟩ : ∃ z₁ z₂ : Circle, z₁ ≠ z₀ ∧ z₂ ≠ z₀ ∧ z₁ ≠ z₂ := by
    refine ⟨Circle.exp 1 * z₀, Circle.exp 2 * z₀, fun e => ?_, fun e => ?_, fun e => ?_⟩
    all_goals first | replace e := mul_eq_right.1 e | replace e := mul_right_cancel e
    · rw [← Circle.exp_zero, Circle.exp_eq_exp] at e
      obtain ⟨m, hm⟩ := e
      rcases le_or_gt m 0 with hm' | hm'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
    · rw [← Circle.exp_zero, Circle.exp_eq_exp] at e
      obtain ⟨m, hm⟩ := e
      rcases le_or_gt m 0 with hm' | hm'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
    · rw [Circle.exp_eq_exp] at e
      obtain ⟨m, hm⟩ := e
      rcases le_or_gt 0 m with hm' | hm'
      · have : (0 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [Real.pi_gt_three]
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith [Real.pi_gt_three]
  -- the fibre closures off the pole
  have hoff : ∀ z ≠ z₀, spherePole ∉ closure (Subtype.val '' (p ⁻¹' {z})) := by
    intro z hz hm
    have h1 : spherePole ∈ Subtype.val '' (p ⁻¹' {z}) := by
      rw [← closure_fibre_diff_carrier hpc z]
      exact ⟨hm, hpole⟩
    obtain ⟨x, hx, hxp⟩ := h1
    exact hz (hx.symm.trans (congrArg p (Subtype.ext hxp)))
  set F := stereoInv ⁻¹' closure (Subtype.val '' (p ⁻¹' {z₁})) with hF
  set F' := stereoInv ⁻¹' closure (Subtype.val '' (p ⁻¹' {z₂})) with hF'
  obtain ⟨ν, hsur⟩ := exists_isOrientedSurface_preimage_stereoInv (hsurf z₁) (hoff z₁ h10)
  obtain ⟨ν', hsur'⟩ := exists_isOrientedSurface_preimage_stereoInv (hsurf z₂) (hoff z₂ h20)
  -- a basis, its matrix and the duality
  obtain ⟨r, x₀, a, b, hsm, hb⟩ := hsur.exists_basis_smooth_loops
  choose g hrep hgb using hb
  have hsur₀ := hsur
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := hsur₀
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves hFc hint hedge hν hunit
    (fun γ w hγ hw => (ho γ w hγ hw).1)
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  have hSM : IsSeifertMatrix L S :=
    ⟨F, ν, hsur, x₀, a, b, hsm, fun i => ⟨g i, hrep i, hgb i⟩, hS⟩
  obtain ⟨u₀, φ, hφ, hφU, κ, Ip, Im, ℓ, hκ, hℓp, hℓm, hrel, huniv, hμ, -⟩ :=
    hsur.exists_module_linking_ker x₀ a hsm g hrep S hS
  obtain ⟨μ, hμ1, hμ2⟩ := L.exists_forall_componentLinkingHom_eq (u₀ : ↥(L.carrier)ᶜ)
  have hℓ : Function.Bijective ℓ :=
    (hμ μ hμ1 hμ2).2 (L.closure_range_abelianization_eq_top _ μ hμ1 hμ2) b hgb
  have hpres := Alexander.isPresentationMatrix_of_seifert_presentation b κ Ip Im ℓ S
    (fun i j => by rw [hgb j]; exact hℓp i j) (fun i j => by rw [hgb j]; exact hℓm i j)
    hℓ hrel huniv
  have hord := Module.isOrder_det_of_isPresentationMatrix _ hpres
  -- the connected fibre in the complement of `F`
  have hcar' : ∀ x, stereoInv x ∈ L.toSphere.carrier ↔ x ∈ L.carrier := fun x => by
    rw [Link.carrier_toSphere]
    exact stereoInv_injective.mem_set_image
  have hconn' : IsPathConnected (F' \ L.carrier) := by
    obtain ⟨⟨g', hT'⟩, hint', hedge', -⟩ := hsur'
    have := hT'.connectedSpace
    exact isPathConnected_diff_of_isSurfaceWithEdgeAt
      (isConnected_iff_connectedSpace.2 inferInstance) hint' hedge'
  let A := {x : ↥(L.carrier)ᶜ // (x : EuclideanSpace ℝ (Fin 3)) ∈ F'}
  let ι : C(↥(L.carrier)ᶜ, ↥(L.toSphere.carrier)ᶜ) :=
    ⟨fun x => ⟨stereoInv x, fun hm => x.2 ((hcar' _).1 hm)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hfib : ∀ w : ↥(p ⁻¹' {z₂}), ∃ x : ↥(L.carrier)ᶜ, ι x = (w : ↥(L.toSphere.carrier)ᶜ) := by
    intro w
    have hne : ((w : ↥(L.toSphere.carrier)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      intro he
      refine h20 (w.2.symm.trans (congrArg p (Subtype.ext ?_)))
      exact he
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, fun hm => w.1.2 (hx ▸ (hcar' x).2 hm)⟩, Subtype.ext hx⟩
  choose jv hjv using hfib
  have hjc : Continuous jv := by
    rw [(isEmbedding_stereoInv.comp Topology.IsEmbedding.subtypeVal).continuous_iff]
    refine (continuous_subtype_val.comp continuous_subtype_val).congr fun w => ?_
    exact (congrArg Subtype.val (hjv w)).symm
  have hjU : ∀ w, jv w ∈ cutOpen F L.carrier := by
    intro w hm
    have h1 : stereoInv (jv w : EuclideanSpace ℝ (Fin 3)) ∈
        closure (Subtype.val '' (p ⁻¹' {z₁})) \ L.toSphere.carrier :=
      ⟨hm, fun h => (jv w).2 ((hcar' _).1 h)⟩
    rw [closure_fibre_diff_carrier hpc] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have h2 : x = (w : ↥(L.toSphere.carrier)ᶜ) := (Subtype.ext hxe).trans (hjv w)
    exact h12 (hx.symm.trans ((congrArg p h2).trans w.2))
  let j : C(↥(p ⁻¹' {z₂}), ↥(cutOpen F L.carrier)) :=
    ⟨fun w => ⟨jv w, hjU w⟩, hjc.subtype_mk _⟩
  have hfc : IsPathConnected (p ⁻¹' {z₂}) := by
    have hr : range (fun x : ↥(F' \ L.carrier) => ι ⟨x, x.2.2⟩) = p ⁻¹' {z₂} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        have h1 : stereoInv (x : EuclideanSpace ℝ (Fin 3)) ∈
            closure (Subtype.val '' (p ⁻¹' {z₂})) \ L.toSphere.carrier :=
          ⟨x.2.1, fun h => x.2.2 ((hcar' _).1 h)⟩
        rw [closure_fibre_diff_carrier hpc] at h1
        obtain ⟨y, hy, hye⟩ := h1
        have h2 : y = ι ⟨x, x.2.2⟩ := Subtype.ext hye
        show ι ⟨x, x.2.2⟩ ∈ p ⁻¹' {z₂}
        exact h2 ▸ hy
      · intro hw
        refine ⟨⟨jv ⟨w, hw⟩, ?_, (jv ⟨w, hw⟩).2⟩, hjv ⟨w, hw⟩⟩
        show stereoInv _ ∈ closure _
        exact subset_closure ⟨w, hw, (congrArg Subtype.val (hjv ⟨w, hw⟩)).symm⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hconn'
    rw [← hr]
    exact isPathConnected_range (by fun_prop)
  obtain ⟨w₀, hw₀⟩ := hfc.nonempty
  let a₂ : ↥(p ⁻¹' {z₂}) := ⟨w₀, hw₀⟩
  let v : ↥(cutOpen F L.carrier) := j a₂
  have hU : IsPathConnected (cutOpen F L.carrier) := by
    have := hType.connectedSpace
    exact isPathConnected_cutOpen hFc hint hedge ⟨L 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
      (isPreconnected_diff_of_isSurfaceWithEdgeAt
        (isPreconnected_iff_preconnectedSpace.2 inferInstance) hedge)
  have := isPathConnected_iff_pathConnectedSpace.1 hU
  let δ : Path v u₀ := PathConnectedSpace.somePath v u₀
  let val : C(↥(cutOpen F L.carrier), ↥(L.carrier)ᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
  let τ := FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.map val.continuous)
  -- the inclusion in the sphere is bijective on groups
  have : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ := by
    rw [← isPathConnected_iff_pathConnectedSpace, Link.carrier_toSphere]
    exact isPathConnected_compl_image_stereoInv
      (isCompact_iUnion fun i =>
        (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous)
      L.isPathConnected_carrier_compl
  have hι : Function.Bijective (FundamentalGroup.map ι (val v)) :=
    map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hcar' ι (fun _ => rfl) _
  -- every element of the kernel of `φ` comes from the surface complement
  have hgen : ∀ k : φ.ker, ∃ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
      FundamentalGroup.map val u₀ γ = (k : FundamentalGroup ↥(L.carrier)ᶜ (val u₀)) := by
    intro k
    let E := MulEquiv.ofBijective (FundamentalGroup.map ι (val v)) hι
    have hEa : ι (val v) = (a₂ : ↥(L.toSphere.carrier)ᶜ) := hjv a₂
    have key : ∀ (a' : ↥(p ⁻¹' {z₂})), ι (val (j a')) = (a' : ↥(L.toSphere.carrier)ᶜ) :=
      fun a' => hjv a'
    let c : C(↥(p ⁻¹' {z₂}), ↥(L.toSphere.carrier)ᶜ) := ι.comp (val.comp j)
    have hc : c = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext key
    let Q : Path (ι (val v)) (a₂ : ↥(L.toSphere.carrier)ᶜ) := (Path.refl _).cast rfl hEa.symm
    let W := FundamentalGroup.fundamentalGroupMulEquivOfPath Q
    let ψ : FundamentalGroup ↥(L.toSphere.carrier)ᶜ (a₂ : ↥(L.toSphere.carrier)ᶜ) →*
        Multiplicative ℤ := φ.comp (τ.toMonoidHom.comp (E.symm.toMonoidHom.comp W.symm.toMonoidHom))
    have hW : ∀ β, W.symm (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z₂}), ↥(L.toSphere.carrier)ᶜ)) a₂ β) =
          FundamentalGroup.map ι (val v) (FundamentalGroup.map val v
            (FundamentalGroup.map j a₂ β)) := by
      intro β
      have key2 : ∀ (c' : C(↥(p ⁻¹' {z₂}), ↥(L.toSphere.carrier)ᶜ)), c = c' →
          ∀ e' : c a₂ = c' a₂,
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            ((Path.refl (c a₂)).cast rfl e'.symm)).symm (FundamentalGroup.map c' a₂ β) =
              FundamentalGroup.map c a₂ β := by
        rintro c' rfl e'
        rw [MulEquiv.symm_apply_eq]
        exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm
      refine (key2 _ hc hEa).trans ?_
      exact (FundamentalGroup.map_comp_apply ι (val.comp j) a₂ β).trans
        (congrArg _ (FundamentalGroup.map_comp_apply val j a₂ β))
    have hτ : ∀ γ, τ (FundamentalGroup.map val v γ) = FundamentalGroup.map val u₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ γ) := fun γ =>
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath val δ γ).symm
    have hψt : ∀ β, ψ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z₂}), ↥(L.toSphere.carrier)ᶜ)) a₂ β) =
          1 := by
      intro β
      show φ (τ (E.symm (W.symm _))) = 1
      rw [hW, show E.symm (FundamentalGroup.map ι (val v) _) = _ from E.symm_apply_apply _, hτ]
      exact MonoidHom.mem_ker.1 (hφU _)
    have hψs : Function.Surjective ψ :=
      hφ.comp (τ.surjective.comp (E.symm.surjective.comp W.symm.surjective))
    obtain ⟨β, hβ⟩ := mem_range_of_mem_ker hp z₂ hfc a₂ ψ hψs hψt
      (α := W (E (τ.symm k))) (by
        show φ (τ (E.symm (W.symm (W (E (τ.symm k)))))) = 1
        rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
        exact k.2)
    refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map j a₂ β), ?_⟩
    have h1 := congrArg W.symm hβ
    rw [hW, MulEquiv.symm_apply_apply] at h1
    rw [← hτ, show FundamentalGroup.map val v (FundamentalGroup.map j a₂ β) = τ.symm k from
      hι.1 h1, MulEquiv.apply_symm_apply]
  -- so the module is a finitely generated abelian group
  have : _root_.Module.Finite ℤ (Alexander.Module φ hφ) := by
    let e := AddEquiv.ofBijective ℓ hℓ
    refine Module.Finite.of_surjective ((κ.comp e.symm.toAddMonoidHom).toIntLinearMap) ?_
    intro m
    obtain ⟨k, rfl⟩ := Alexander.Module.mk_surjective φ hφ m
    obtain ⟨γ, hγ⟩ := hgen k
    refine ⟨e (Additive.ofMul (Abelianization.of γ)), ?_⟩
    show κ (e.symm (e _)) = _
    rw [AddEquiv.symm_apply_apply, hκ]
    exact congrArg _ (Subtype.ext hγ)
  obtain ⟨f, hf, -, hassoc⟩ := exists_monic_associated_of_isOrder hord
  exact ⟨r, S, hSM,
    isMonic_of_associated_toLaurent hf ((S.associated_seifertAlexander).symm.trans hassoc)⟩

end Knot
