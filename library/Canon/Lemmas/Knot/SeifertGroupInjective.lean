/-
A Seifert surface of genus equal to the degree of the Alexander polynomial: its group injects.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Alexander.SeifertInjective
import Canon.Lemmas.GroupTheory.FreeHomology
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertSurfaceGroup
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PlanarPush

/-!
# Maps of a knot group that are injective on a Seifert surface

Let `F` be a Seifert surface of genus `g` of a knot, with `g` the degree of the Alexander
polynomial.  Then the first homology of `F` injects into the Alexander module, so a homomorphism
of the knot group to a group with free commutator subgroup that is injective on the rational
Alexander module is injective on the fundamental group of `F`.

## Main results

* `Knot.of_map_mem_commutator_commutator`: the first homology of a surface of `ℝ³` with
  non-degenerate Seifert matrix injects into the Alexander module.
* `Knot.IsSeifertSurface.injective_comp_map_of_coeff_ne_zero`: the injectivity on the surface.
* `Knot.IsSeifertSurface.eq_one_of_coeff_ne_zero`: loops of the surface killed by such a
  homomorphism are trivial in the knot group.
-/

open scoped Manifold ContDiff Topology commutatorElement
open LaurentPolynomial Metric Set

/-- An isomorphism of groups matches the commutator subgroups. -/
theorem MulEquiv.mem_commutator_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {a : G} :
    e a ∈ commutator H ↔ a ∈ commutator G := by
  have h : (commutator G).map e.toMonoidHom = commutator H := by
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective, commutator_def]
  rw [← h]
  exact Subgroup.mem_map_iff_mem e.injective

/-- An isomorphism of groups matches the second derived subgroups. -/
theorem MulEquiv.mem_commutator_commutator_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {a : G} :
    e a ∈ ⁅commutator H, commutator H⁆ ↔ a ∈ ⁅commutator G, commutator G⁆ := by
  have h : (⁅commutator G, commutator G⁆).map e.toMonoidHom = ⁅commutator H, commutator H⁆ := by
    rw [Subgroup.map_commutator, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective, commutator_def]
  rw [← h]
  exact Subgroup.mem_map_iff_mem e.injective

/-- The class of an element of the kernel in the Alexander module vanishes exactly on the
commutator of the kernel with itself. -/
theorem Alexander.Module.mk_eq_zero_iff {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (k : φ.ker) :
    Alexander.Module.mk φ hφ k = 0 ↔ (k : G) ∈ ⁅φ.ker, φ.ker⁆ := by
  rw [← Alexander.Module.mk_one φ hφ, Alexander.Module.mk_eq_mk_iff, mul_one, inv_mem_iff,
    ← Subgroup.map_subtype_commutator]
  exact (Subgroup.mem_map_iff_mem φ.ker.subtype_injective).symm

/-- A multiple of the class of an element of the kernel vanishes exactly when the power lies in
the commutator of the kernel with itself. -/
theorem Alexander.Module.zsmul_mk_eq_zero_iff {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (k : φ.ker) (m : ℤ) :
    m • Alexander.Module.mk φ hφ k = 0 ↔ (k : G) ^ m ∈ ⁅φ.ker, φ.ker⁆ := by
  have h : m • Alexander.Module.mk φ hφ k = Alexander.Module.mk φ hφ (k ^ m) :=
    ((congrArg Additive.ofMul (map_zpow Abelianization.of k m)).trans (ofMul_zpow _ _)).symm
  rw [h, Alexander.Module.mk_eq_zero_iff, Subgroup.coe_zpow]

/-- A homomorphism to a group with free commutator subgroup is injective on a free group of
finite rank mapped into the commutator subgroup, if on the image it reflects the second derived
subgroup up to powers and the free group's homology injects. -/
theorem MonoidHom.injective_comp_of_commutator {α : Type*} [Finite α] {P G H : Type*} [Group P]
    [Group G] [Group H] [IsFreeGroup ↥(commutator H)] (e : P ≃* FreeGroup α) (f : P →* G)
    (hf : ∀ y, f y ∈ commutator G)
    (hf' : ∀ y, f y ∈ ⁅commutator G, commutator G⁆ → Abelianization.of y = 1) (ψ : G →* H)
    (hψ : ∀ x ∈ commutator G, ψ x ∈ ⁅commutator H, commutator H⁆ →
      ∃ m : ℤ, m ≠ 0 ∧ x ^ m ∈ ⁅commutator G, commutator G⁆) :
    Function.Injective (ψ.comp f) := by
  have hψC : (commutator G).map ψ ≤ commutator H := by
    rw [commutator_def, Subgroup.map_commutator, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  let g : FreeGroup α →* ↥(commutator H) := ((ψ.comp f).comp e.symm.toMonoidHom).codRestrict _
    fun x => hψC (Subgroup.mem_map_of_mem ψ (hf _))
  have hg : Function.Injective g := by
    refine g.injective_of_abelianization_of_eq_one fun x hx => ?_
    have h1 : ψ (f (e.symm x)) ∈ ⁅commutator H, commutator H⁆ := by
      rw [← Subgroup.map_subtype_commutator]
      exact ⟨g x, (QuotientGroup.eq_one_iff _).1 hx, rfl⟩
    obtain ⟨m, hm, hxm⟩ := hψ _ (hf _) h1
    rw [← map_zpow, ← map_zpow] at hxm
    have h2 : (Abelianization.of x) ^ m = 1 := by
      rw [← map_zpow]
      have h3 := congrArg (Abelianization.map e.toMonoidHom) (hf' _ hxm)
      rwa [Abelianization.map_of, map_one, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] at h3
    let a : FreeAbelianGroup α := Additive.ofMul (Abelianization.of x)
    have ha : m • a = 0 := (ofMul_zpow m _).symm.trans (congrArg Additive.ofMul h2)
    have h4 : m • FreeAbelianGroup.equivFinsupp α a = 0 := by rw [← map_zsmul, ha, map_zero]
    have h5 : a = 0 := (FreeAbelianGroup.equivFinsupp α).map_eq_zero_iff.1
      ((smul_eq_zero.1 h4).resolve_left hm)
    exact congrArg Additive.toMul h5
  intro y z hyz
  refine e.injective (hg (Subtype.ext ?_))
  show ψ (f (e.symm (e y))) = ψ (f (e.symm (e z)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact hyz

/-- The property that loops land in the commutator subgroup, and in the second derived subgroup
only if their homology class is zero, passes along homeomorphisms of the sources and maps of the
targets that are bijective on fundamental groups. -/
theorem FundamentalGroup.mem_commutator_commutator_transfer {A A' X X' : Type*}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace X] [TopologicalSpace X']
    (e : A' ≃ₜ A) (θ : C(X', X)) (hθ : ∀ x, Function.Bijective (FundamentalGroup.map θ x))
    (j : C(A, X)) (j' : C(A', X')) (hcomm : ∀ a, j (e a) = θ (j' a))
    (h : ∀ (b : A') (γ : FundamentalGroup A' b),
      FundamentalGroup.map j' b γ ∈ commutator (FundamentalGroup X' (j' b)) ∧
        (FundamentalGroup.map j' b γ ∈ ⁅commutator (FundamentalGroup X' (j' b)),
            commutator (FundamentalGroup X' (j' b))⁆ → Abelianization.of γ = 1))
    {b₀ : A} (γ : FundamentalGroup A b₀) :
    FundamentalGroup.map j b₀ γ ∈ commutator (FundamentalGroup X (j b₀)) ∧
      (FundamentalGroup.map j b₀ γ ∈ ⁅commutator (FundamentalGroup X (j b₀)),
          commutator (FundamentalGroup X (j b₀))⁆ → Abelianization.of γ = 1) := by
  let i : C(A, A') := ⟨e.symm, e.symm.continuous⟩
  obtain rfl : j = θ.comp (j'.comp i) :=
    ContinuousMap.ext fun a => by simpa [i] using hcomm (e.symm a)
  have hi : Function.Bijective (FundamentalGroup.map i b₀) :=
    FundamentalGroup.map_homeomorph_bijective e.symm b₀
  let w := MulEquiv.ofBijective (FundamentalGroup.map θ (j' (i b₀))) (hθ _)
  have hmap : FundamentalGroup.map (θ.comp (j'.comp i)) b₀ γ =
      w (FundamentalGroup.map j' (i b₀) (FundamentalGroup.map i b₀ γ)) :=
    (FundamentalGroup.map_comp_apply θ (j'.comp i) b₀ γ).trans
      (congrArg _ (FundamentalGroup.map_comp_apply j' i b₀ γ))
  obtain ⟨h1, h2⟩ := h _ (FundamentalGroup.map i b₀ γ)
  refine ⟨hmap ▸ w.mem_commutator_iff.2 h1, fun hγ => ?_⟩
  rw [hmap] at hγ
  exact (QuotientGroup.eq_one_iff γ).2 ((MulEquiv.mem_commutator_iff (MulEquiv.ofBijective _ hi)).1
    ((QuotientGroup.eq_one_iff _).1 (h2 (w.mem_commutator_commutator_iff.1 hγ))))

namespace Knot

section Euclidean

variable {F K : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The first homology of a surface injects into the Alexander module.**  Let `F` be a compact
smooth surface in `ℝ³` with boundary curve `K` and a Seifert matrix of non-zero determinant.
A loop of `F \ K` is in the commutator subgroup of the group of the complement of `K`, and in
the second derived subgroup only if its class in the first homology of `F \ K` is zero. -/
theorem of_map_mem_commutator_commutator (hK : IsClosed K) (hKne : K.Nonempty)
    (hF : IsCompact F)
    (hint : ∀ p ∈ F \ K, IsSurfaceAt F p) (hedge : ∀ p ∈ K, IsSurfaceWithEdgeAt F K p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0) (hB : IsPathConnected (F \ K))
    (hcyc : ∀ x : ↥(Kᶜ), IsCyclic (Abelianization (FundamentalGroup ↥(Kᶜ) x)))
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hdetS : S.det ≠ 0) (j : C(↥(F \ K), ↥(Kᶜ)))
    (hj : ∀ p, (j p : EuclideanSpace ℝ (Fin 3)) = p) {b₀ : ↥(F \ K)}
    (γ : FundamentalGroup ↥(F \ K) b₀) :
    FundamentalGroup.map j b₀ γ ∈ commutator (FundamentalGroup ↥(Kᶜ) (j b₀)) ∧
      (FundamentalGroup.map j b₀ γ ∈ ⁅commutator (FundamentalGroup ↥(Kᶜ) (j b₀)),
          commutator (FundamentalGroup ↥(Kᶜ) (j b₀))⁆ → Abelianization.of γ = 1) := by
  have hFcl : IsClosed F := hF.isClosed
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ K := fun p =>
    ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl, fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hS
  choose β hβrep hβb using hb
  have hU : IsPathConnected (cutOpen F K) :=
    isPathConnected_cutOpen hF hint hedge hKne hB.isConnected.isPreconnected
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hUpc : PathConnectedSpace ↥(cutOpen F K) := isPathConnected_iff_pathConnectedSpace.1 hU
  have hBpc : PathConnectedSpace ↥(F \ K) := isPathConnected_iff_pathConnectedSpace.1 hB
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, hℓp, hℓm, hpush⟩ :=
    exists_pushOff_homs hF hint hedge hν hunit ho hU x₀ ⟨u₀, hu₀⟩ a hsm β hβrep S hSev
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦm⟩ := exists_bicollar_real hK hint hν hunit ho hε₀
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
  obtain ⟨n, hn, hnU, -, hunivCut⟩ := Alexander.exists_module_of_cut Φ hΦ (cutOpen F K)
    (isOpen_cutOpen hFcl) hU hUc ip im (fun _ => rfl) (fun _ => rfl) ⟨u₀, hu₀⟩
  have hcycI := hcyc u₀
  have hker : n.ker = commutator (FundamentalGroup ↥(Kᶜ) u₀) :=
    MonoidHom.ker_eq_commutator_of_isCyclic_abelianization n hn
  let val : C(↥(cutOpen F K), ↥(Kᶜ)) := ⟨Subtype.val, continuous_subtype_val⟩
  let jk : FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩ →* n.ker :=
    (FundamentalGroup.map val ⟨u₀, hu₀⟩).codRestrict n.ker hnU
  let κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)) →+
      Alexander.Module n hn :=
    show _ →+ Additive (Abelianization n.ker) from MonoidHom.toAdditive (Abelianization.map jk)
  have hκ : ∀ w, κ (Additive.ofMul (Abelianization.of w)) =
      Alexander.Module.mk n hn ⟨_, hnU w⟩ := fun w => rfl
  have hp : ∀ i k, ℓ (Ip (b k)) i = S i k := fun i k => by rw [hβb k]; exact hℓp i k
  have hm : ∀ i k, ℓ (Im (b k)) i = S k i := fun i k => by rw [hβb k]; exact hℓm i k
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
    refine ⟨G, fun y => ?_, fun G' hG' => hGu G' fun w => ?_⟩
    · obtain ⟨w, rfl⟩ := exists_eq_ofMul_abelianizationOf y
      rw [hκ]
      exact hG w
    · rw [← hκ]
      exact hG' _
  -- a closed curve through the given loop, and its push-off
  obtain ⟨c, hc⟩ : ∃ c : C(Circle, ↥(F \ K)), FundamentalGroup.RepresentsLoop γ c := by
    induction γ using Quotient.inductionOn with | _ l =>
    obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap l
    exact ⟨c, FundamentalGroup.representsLoop_fromPath l c hc⟩
  obtain ⟨gp, hgp⟩ := FundamentalGroup.exists_representsLoop
    (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (ip.comp c)
  obtain ⟨gm, hgm⟩ := FundamentalGroup.exists_representsLoop
    (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (im.comp c)
  -- the push-off is homotopic to the curve in the complement of `K`
  have hjΦ : (j.comp c).Homotopic (val.comp (ip.comp c)) :=
    ⟨{ toFun := fun q => Φ (c q.2, (q.1 : ℝ))
       continuous_toFun := hΦ.continuous.comp ((c.continuous.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
       map_zero_left := fun z => Subtype.ext (by simp [hΦ0, hj])
       map_one_left := fun z => by simp [val, ip] }⟩
  have hjrep : FundamentalGroup.RepresentsLoop (FundamentalGroup.map j b₀ γ)
      (val.comp (ip.comp c)) := (hc.map j).of_homotopic hjΦ
  obtain ⟨p⟩ : Joined (val ⟨u₀, hu₀⟩) (j b₀) := (hgp.map val).joined.trans hjrep.joined.symm
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  have hconj : IsConj (e (FundamentalGroup.map val ⟨u₀, hu₀⟩ gp))
      (FundamentalGroup.map j b₀ γ) :=
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff p).2 (hgp.map val)).isConj hjrep
  obtain ⟨u, hu⟩ := isConj_iff.1 hconj
  have hmem : FundamentalGroup.map val ⟨u₀, hu₀⟩ gp ∈ commutator _ := hker ▸ hnU gp
  refine ⟨hu ▸ (inferInstance : (commutator _).Normal).conj_mem _
    (e.mem_commutator_iff.2 hmem) u, fun hγ => ?_⟩
  -- the class of the push-off in the module vanishes
  have h2 : FundamentalGroup.map val ⟨u₀, hu₀⟩ gp ∈
      ⁅commutator (FundamentalGroup ↥(Kᶜ) u₀), commutator (FundamentalGroup ↥(Kᶜ) u₀)⁆ := by
    refine e.mem_commutator_commutator_iff.1 ?_
    rw [← hu] at hγ
    have h := (Subgroup.commutator_normal _ _).conj_mem _ hγ u⁻¹
    rwa [show ∀ x, u⁻¹ * (u * x * u⁻¹) * u⁻¹⁻¹ = x from fun x => by group] at h
  have hzero : κ (Additive.ofMul (Abelianization.of gp)) = 0 := by
    rw [hκ]
    refine (Alexander.Module.mk_eq_zero_iff n hn _).2 ?_
    rw [← hker] at h2
    exact h2
  obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop x₀ ((inclDiff F K).comp c)
  rw [(hpush ip im hΦp hΦm c gp gm h hgp hgm hh).1] at hzero
  have hh0 : h ∈ commutator (FundamentalGroup F x₀) :=
    (QuotientGroup.eq_one_iff h).1 (congrArg Additive.toMul
      (Alexander.eq_zero_of_seifert_presentation b κ Ip Im ℓ S hdetS hp hm huniv hzero))
  -- move the class from the surface to the surface without its boundary
  let p' : Path x₀ (inclDiff F K b₀) := PathConnectedSpace.somePath _ _
  have hconj' : IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath p' h)
      (FundamentalGroup.map (inclDiff F K) b₀ γ) :=
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff p').2 hh).isConj (hc.map _)
  obtain ⟨u', hu'⟩ := isConj_iff.1 hconj'
  have hincl : FundamentalGroup.map (inclDiff F K) b₀ γ ∈ commutator _ :=
    hu' ▸ (inferInstance : (commutator _).Normal).conj_mem _
      ((MulEquiv.mem_commutator_iff _).2 hh0) u'
  let φ : ↥(F \ K) ≃ₜ {p : F // Surface.IsPlanarAt p} :=
    { toFun := fun p => ⟨inclDiff F K p, (hplanar _).2 p.2.2⟩
      invFun := fun p => ⟨p.1, p.1.2, (hplanar _).1 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hbij : Function.Bijective (FundamentalGroup.map (inclDiff F K) b₀) := by
    let vp : C({p : F // Surface.IsPlanarAt p}, F) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : Function.Bijective (FundamentalGroup.map
        (⟨φ, φ.continuous⟩ : C(↥(F \ K), {p : F // Surface.IsPlanarAt p})) b₀) :=
      FundamentalGroup.map_bijective_of_homotopyEquiv φ.toHomotopyEquiv b₀
    have h2 := hType.bijective_map_isPlanarAt (φ b₀)
    have h3 : (FundamentalGroup.map (inclDiff F K) b₀ : _ → _) =
        (FundamentalGroup.map vp (φ b₀)) ∘ FundamentalGroup.map
          (⟨φ, φ.continuous⟩ : C(↥(F \ K), {p : F // Surface.IsPlanarAt p})) b₀ := by
      funext w
      exact FundamentalGroup.map_comp_apply vp ⟨φ, φ.continuous⟩ b₀ w
    rw [h3]
    exact h2.comp h1
  exact (QuotientGroup.eq_one_iff γ).2
    ((MulEquiv.mem_commutator_iff (MulEquiv.ofBijective _ hbij)).1 hincl)

end Euclidean

/-- The first homology of a Seifert surface of genus `g` of a knot of `ℝ³` injects into the
Alexander module, if the normalised Alexander polynomial of the image in the 3-sphere has a
non-zero coefficient at `T ^ g`. -/
theorem IsSeifertSurface.of_map_mem_commutator_commutator_euclidean
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface k F) {g : ℕ} (hg : Surface.IsOfType F g 1 0) {Δ : ℤ[T;T⁻¹]}
    (hnorm : Alexander.IsNormalizedAlexanderPolynomial k.toSphere.complement Δ)
    (htop : Δ.coeff (g : ℤ) ≠ 0) (j : C(↥(F \ k.carrier), ↥(k.carrierᶜ)))
    (hj : ∀ p, (j p : EuclideanSpace ℝ (Fin 3)) = p) {b₀ : ↥(F \ k.carrier)}
    (γ : FundamentalGroup ↥(F \ k.carrier) b₀) :
    FundamentalGroup.map j b₀ γ ∈ commutator (FundamentalGroup ↥(k.carrierᶜ) (j b₀)) ∧
      (FundamentalGroup.map j b₀ γ ∈ ⁅commutator (FundamentalGroup ↥(k.carrierᶜ) (j b₀)),
          commutator (FundamentalGroup ↥(k.carrierᶜ) (j b₀))⁆ → Abelianization.of γ = 1) := by
  obtain ⟨ν, S, hor, hOn⟩ := h.exists_isSeifertMatrixOn hg
  have hSM : IsSeifertMatrix k S := ⟨F, ν, hor, hOn⟩
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := hor
  have hdet : (S - S.transpose).det = 1 := by
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := id hOn
    exact (det_seifertMatrix_sub_transpose k.isClosed_carrier h.isCompact hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hg (fun p => h.isPlanarAt_iff p) a hsm b hb S hSev).2
  have hdetS : S.det ≠ 0 := by
    have heq := (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix k.toSphere k
      (Link.IsotopicB.refl _) S hSM).2 Δ hnorm.1 ⟨hnorm.2.1, hnorm.2.2⟩
    rw [← (Alexander.isConwayNormalized_det_seifert S hdet).2] at heq
    rw [LaurentPolynomial.mapDomain_two_mul_injective heq, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((2 * g : ℕ) : ℤ) fun m _ => by omega,
      one_mul] at htop
    have hcard := Alexander.coeff_det_T_smul_sub_transpose S
    rw [Fintype.card_fin] at hcard
    rwa [hcard] at htop
  exact Knot.of_map_mem_commutator_commutator k.isClosed_carrier (carrier_nonempty k) h.isCompact
    hint hedge hν hunit (fun γ w h1 h2 => (ho γ w h1 h2).1) hg h.isPathConnected_diff
    (by rw [carrier_eq_range_of_knot k]
        exact isCyclic_abelianization_fundamentalGroup_compl_range k)
    hOn hdetS j hj γ

/-- **The first homology of a Seifert surface injects into the Alexander module.**  Let `F` be a
Seifert surface of genus `g` of a knot of the 3-sphere whose normalised Alexander polynomial has
a non-zero coefficient at `T ^ g`.  A loop of `F` off the knot is in the commutator subgroup of
the knot group, and in the second derived subgroup only if its homology class is zero. -/
theorem IsSeifertSurface.of_map_mem_commutator_commutator
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) {Δ : ℤ[T;T⁻¹]}
    (hnorm : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (htop : Δ.coeff (g : ℤ) ≠ 0) (j : C(↥(F \ K.carrier), ↥K.complement))
    (hj : ∀ p, (j p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = p) {b₀ : ↥(F \ K.carrier)}
    (γ : FundamentalGroup ↥(F \ K.carrier) b₀) :
    FundamentalGroup.map j b₀ γ ∈ commutator (FundamentalGroup ↥K.complement (j b₀)) ∧
      (FundamentalGroup.map j b₀ γ ∈ ⁅commutator (FundamentalGroup ↥K.complement (j b₀)),
          commutator (FundamentalGroup ↥K.complement (j b₀))⁆ → Abelianization.of γ = 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ F := by
    by_contra hall
    push Not at hall
    exact h.ne_univ (eq_univ_of_forall hall)
  obtain ⟨B, hB, -⟩ := Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  set Φ := Manifold.sphereDiffeomorph (n := 3) B.symm with hΦ
  have hΦq : Φ q = spherePole := by
    refine Subtype.ext ?_
    rw [hΦ, Manifold.coe_sphereDiffeomorph, ← hB, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hpole : spherePole ∉ Φ '' F := by
    rintro ⟨x, hx, hxp⟩
    exact hq (Φ.injective (hxp.trans hΦq.symm) ▸ hx)
  set L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 := K.rotate B.symm with hL
  have hcar : L.carrier = Φ '' K.carrier := Link.carrier_map _ _ _ _ _
  have hpoleL : spherePole ∉ L.carrier := by
    rw [hcar]
    exact fun hp => hpole (image_mono h.carrier_subset hp)
  obtain ⟨k, hk, -⟩ := Link.exists_toSphere_eq L
    fun i t hit => hpoleL (mem_iUnion.2 ⟨i, hit ▸ mem_range_self t⟩)
  have hmem : ∀ y, stereoInv y ∈ L.carrier ↔ y ∈ k.carrier := fun y => by
    rw [← hk, Link.carrier_toSphere, stereoInv_injective.mem_set_image]
  -- the surface and its normalised polynomial in `ℝ³`
  have hLG : IsSeifertSurface k.toSphere (Φ '' F) := hk ▸ h.image Φ (by simp) hcar
  have hk3 : IsSeifertSurface k (stereoInv ⁻¹' (Φ '' F)) := hLG.of_toSphere hpole
  have hg3 : Surface.IsOfType ↥(stereoInv ⁻¹' (Φ '' F)) g 1 0 :=
    isOfType_preimage_stereoInv hpole (hg.of_homeomorph (Φ.toHomeomorph.image F))
  have hnorm' : Alexander.IsNormalizedAlexanderPolynomial k.toSphere.complement Δ :=
    ⟨hnorm.1.of_homeomorph (complHomeomorph Φ.toHomeomorph (C := K.carrier)
      (C' := k.toSphere.carrier) (by rw [hk]; exact hcar)), hnorm.2⟩
  -- the maps between the pieces
  have hθm : ∀ y : ↥(k.carrierᶜ), Φ.symm (stereoInv y) ∈ K.complement := fun y hy =>
    y.2 ((hmem y).1 (hcar ▸ ⟨_, hy, Φ.apply_symm_apply _⟩))
  let θ : C(↥(k.carrierᶜ), ↥K.complement) := ⟨fun y => ⟨Φ.symm (stereoInv y), hθm y⟩,
    (Φ.symm.continuous.comp (isEmbedding_stereoInv.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩
  have hπm : ∀ y : ↥(stereoInv ⁻¹' (Φ '' F) \ k.carrier),
      Φ.symm (stereoInv y) ∈ F \ K.carrier := by
    rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩
    refine ⟨?_, fun hK => hy ((hmem y).1 (hcar ▸ ⟨_, hK, Φ.apply_symm_apply _⟩))⟩
    rw [← hxy]
    exact (Φ.symm_apply_apply x).symm ▸ hx
  let π : C(↥(stereoInv ⁻¹' (Φ '' F) \ k.carrier), ↥(F \ K.carrier)) :=
    ⟨fun y => ⟨Φ.symm (stereoInv y), hπm y⟩, (Φ.symm.continuous.comp
      (isEmbedding_stereoInv.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hπsurj : Function.Surjective π := by
    rintro ⟨p, hpF, hpK⟩
    obtain ⟨y, hy⟩ : Φ p ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact fun hp => hpole (hp ▸ mem_image_of_mem Φ hpF)
    have hyF : stereoInv y ∈ Φ '' F := hy.symm ▸ mem_image_of_mem Φ hpF
    refine ⟨⟨y, hyF, fun hyk => hpK ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hcar ▸ (hmem y).2 hyk
      rwa [Φ.injective (hxy.trans hy)] at hx
    · show Φ.symm (stereoInv y) = p
      rw [hy, Φ.symm_apply_apply]
  have hπ : Topology.IsEmbedding π :=
    ((Φ.symm.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv).comp
      Topology.IsEmbedding.subtypeVal).codRestrict _ hπm
  let j' : C(↥(stereoInv ⁻¹' (Φ '' F) \ k.carrier), ↥(k.carrierᶜ)) :=
    ⟨fun y => ⟨y, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have : PathConnectedSpace ↥(L.carrierᶜ) := L.pathConnectedSpace_complement_knot
  have hθ : ∀ x, Function.Bijective (FundamentalGroup.map θ x) := by
    intro x
    let ι : C(↥(k.carrierᶜ), ↥(L.carrierᶜ)) :=
      ⟨fun y => ⟨stereoInv y, fun hy => y.2 ((hmem y).1 hy)⟩,
      (isEmbedding_stereoInv.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let eL : ↥(L.carrierᶜ) ≃ₜ ↥(K.carrierᶜ) := (complHomeomorph Φ.toHomeomorph hcar).symm
    have h1 := map_bijective_of_coe_eq_stereoInv L.isClosed_carrier hpoleL hmem ι (fun _ => rfl) x
    have h3 : (FundamentalGroup.map θ x : _ → _) =
        FundamentalGroup.map (eL : C(↥(L.carrierᶜ), ↥(K.carrierᶜ))) (ι x) ∘
          FundamentalGroup.map ι x :=
      funext fun w => FundamentalGroup.map_comp_apply (eL : C(↥(L.carrierᶜ), ↥(K.carrierᶜ))) ι x w
    rw [h3]
    exact (FundamentalGroup.map_homeomorph_bijective eL (ι x)).comp h1
  exact FundamentalGroup.mem_commutator_commutator_transfer (hπ.toHomeomorphOfSurjective hπsurj) θ
    hθ j j' (fun a => Subtype.ext (hj _))
    (fun b γ' =>
      hk3.of_map_mem_commutator_commutator_euclidean hg3 hnorm' htop j' (fun _ => rfl) γ')
    γ

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ} {Δ : ℤ[T;T⁻¹]}

/-- **A homomorphism injective on the rational Alexander module is injective on the surface.**
Let `F` be a Seifert surface of genus `g` of a knot of the 3-sphere whose normalised Alexander
polynomial has a non-zero coefficient at `T ^ g`.  Let `ψ` map the knot group to a group with
free commutator subgroup such that an element of the commutator subgroup with image in the second
derived subgroup has a non-zero power in the second derived subgroup, that is, `ψ` is injective
on rational Alexander modules.  Then `ψ` is injective on the fundamental group of `F` off the
knot. -/
theorem IsSeifertSurface.injective_comp_map_of_coeff_ne_zero (h : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0)
    (hnorm : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (htop : Δ.coeff (g : ℤ) ≠ 0) (j : C(↥(F \ K.carrier), ↥K.complement))
    (hj : ∀ p, (j p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = p) (b₀ : ↥(F \ K.carrier))
    {H : Type*} [Group H] [IsFreeGroup ↥(commutator H)]
    (ψ : FundamentalGroup ↥K.complement (j b₀) →* H)
    (hψ : ∀ x ∈ commutator (FundamentalGroup ↥K.complement (j b₀)),
      ψ x ∈ ⁅commutator H, commutator H⁆ → ∃ m : ℤ, m ≠ 0 ∧
        x ^ m ∈ ⁅commutator (FundamentalGroup ↥K.complement (j b₀)),
          commutator (FundamentalGroup ↥K.complement (j b₀))⁆) :
    Function.Injective (ψ.comp (FundamentalGroup.map j b₀)) := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv_freeGroup hg b₀
  exact MonoidHom.injective_comp_of_commutator e _
    (fun γ => (h.of_map_mem_commutator_commutator hg hnorm htop j hj γ).1)
    (fun γ => (h.of_map_mem_commutator_commutator hg hnorm htop j hj γ).2) ψ hψ

/-- **Loops of the surface killed by such a homomorphism are trivial.**  In the setting of
`Knot.IsSeifertSurface.injective_comp_map_of_coeff_ne_zero`, with the homomorphism `ψ` at any base
point, an element of the knot group that represents a closed curve of `F` off the knot and is
killed by `ψ` is trivial. -/
theorem IsSeifertSurface.eq_one_of_coeff_ne_zero (h : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0)
    (hnorm : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (htop : Δ.coeff (g : ℤ) ≠ 0) (j : C(↥(F \ K.carrier), ↥K.complement))
    (hj : ∀ p, (j p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = p) {x₀ : ↥K.complement}
    {H : Type*} [Group H] [IsFreeGroup ↥(commutator H)]
    (ψ : FundamentalGroup ↥K.complement x₀ →* H)
    (hψ : ∀ x ∈ commutator (FundamentalGroup ↥K.complement x₀),
      ψ x ∈ ⁅commutator H, commutator H⁆ → ∃ m : ℤ, m ≠ 0 ∧
        x ^ m ∈ ⁅commutator (FundamentalGroup ↥K.complement x₀),
          commutator (FundamentalGroup ↥K.complement x₀)⁆)
    (c : C(Circle, ↥(F \ K.carrier))) {γ : FundamentalGroup ↥K.complement x₀}
    (hγ : FundamentalGroup.RepresentsLoop γ (j.comp c)) (h1 : ψ γ = 1) :
    γ = 1 ∧ (j.comp c).Nullhomotopic := by
  obtain ⟨q⟩ : Joined x₀ (j (c 1)) := hγ.joined
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  let γ₁ := FundamentalGroup.circleClass c
  have hinj := h.injective_comp_map_of_coeff_ne_zero hg hnorm htop j hj (c 1)
    (ψ.comp e.symm.toMonoidHom) fun x hx hx' => by
      obtain ⟨m, hm, hxm⟩ := hψ _ ((MulEquiv.mem_commutator_iff e.symm).2 hx) hx'
      rw [← map_zpow] at hxm
      exact ⟨m, hm, (MulEquiv.mem_commutator_commutator_iff e.symm).1 hxm⟩
  have hrep := (FundamentalGroup.representsLoop_circleClass c).map j
  obtain ⟨u, hu⟩ := isConj_iff.1
    (hγ.isConj ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).1
      (show FundamentalGroup.RepresentsLoop (e (e.symm (FundamentalGroup.map j (c 1) γ₁)))
        (j.comp c) by rw [e.apply_symm_apply]; exact hrep)))
  have h1' : ψ (e.symm (FundamentalGroup.map j (c 1) γ₁)) = 1 := by
    rw [← hu, map_mul, map_mul, h1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have h2 : γ₁ = 1 := hinj (h1'.trans (map_one _).symm)
  have h3 : γ = 1 := by
    rw [h2, (FundamentalGroup.map j (c 1)).map_one, e.symm.map_one] at hu
    exact mul_left_cancel ((mul_inv_eq_one.1 hu).trans (mul_one u).symm)
  exact ⟨h3, hγ.eq_one_iff_nullhomotopic.1 h3⟩

end Knot
