/-
Linking numbers of pushed-off loops of a surface.
-/
import Canon.Lemmas.Knot.BoundaryLinking
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.SeifertLinkingPairing
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.SumHomCount

/-!
# Linking numbers of pushed-off loops

For a closed curve `K` and a surface `F` pushed off `K` along a field, the linking number of `K`
with a pushed loop depends on the coordinates of the class of the loop only.  For a knot, a loop
off a Seifert surface has linking number `0`, and every homomorphism of the knot group to a
commutative group is trivial on the elements of linking number `0`.

## Main results

* `Knot.linkingHom_map_eq_of_segment`.
* `Knot.linkingHom_map_push_eq_sum`.
* `Knot.componentLinkingHom_map_eq_one_of_notMem`.
* `Knot.map_eq_one_of_componentLinkingHom_eq_one`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- Two maps into the complement of a closed curve that are joined by segments missing the curve
induce the same linking homomorphism. -/
theorem linkingHom_map_eq_of_segment {B : Type*} [TopologicalSpace B]
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (f f' : C(B, ↥(range K)ᶜ))
    (hseg : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (f x : EuclideanSpace ℝ (Fin 3)) + t • (f' x : EuclideanSpace ℝ (Fin 3)) ∉ range K)
    (x : B) (g : FundamentalGroup B x) :
    linkingHom hK hp (f x) (FundamentalGroup.map f x g) =
      linkingHom hK hp (f' x) (FundamentalGroup.map f' x g) := by
  let H : f.Homotopy f' :=
    { toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (f z.2 : EuclideanSpace ℝ (Fin 3)) +
        (z.1 : ℝ) • (f' z.2 : EuclideanSpace ℝ (Fin 3)), hseg z.2 _ z.1.2⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun y => Subtype.ext (by simp)
      map_one_left := fun y => Subtype.ext (by simp) }
  rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H x g, linkingHom_mulEquivOfPath]

/-- **Linking with a pushed loop in coordinates.**  If the push `p ↦ p + ε ν p` carries `F` off
the closed curve `K`, the linking number of `K` with the push of a loop of `F` is the sum of the
coordinates of its class times the linking numbers with the pushes of the basis curves. -/
theorem linkingHom_map_push_eq_sum {F : Set (EuclideanSpace ℝ (Fin 3))} [PathConnectedSpace F]
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (g i)))
    (ε : ℝ) (P : C(F, ↥(range K)ᶜ))
    (hP : ∀ p, (P p : EuclideanSpace ℝ (Fin 3)) = p + ε • ν p)
    (y : F) (q : Path y x₀) (γ : FundamentalGroup F y) :
    Multiplicative.toAdd (linkingHom hK hp (P y) (FundamentalGroup.map P y γ)) =
      ∑ j, b.repr (Additive.ofMul (Abelianization.of
          (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ))) j *
        curveLinkingNumber K (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a j (Circle.exp t))) := by
  let Λ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      ((linkingHom hK hp (P x₀)).comp (FundamentalGroup.map P x₀)))
  have hΛ : ∀ δ, Λ (Additive.ofMul (Abelianization.of δ)) =
      Multiplicative.toAdd (linkingHom hK hp (P x₀) (FundamentalGroup.map P x₀ δ)) := fun δ => rfl
  have hbasis : ∀ j, Λ (b j) = curveLinkingNumber K (fun t =>
      (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a j (Circle.exp t))) := by
    intro j
    have hfun : (fun t : ℝ => (P.comp (a j) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a j (Circle.exp t)) :=
      funext fun t => hP _
    have hc : ContDiff ℝ 1 fun t : ℝ =>
        (P.comp (a j) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
      rw [hfun]
      exact ((hsm j).add ((hν.comp (hsm j)).const_smul ε)).of_le (by simp)
    have h := toAdd_linkingHom_mul_of_representsLoop hK hp ((hrep j).map P) hc
    rw [hfun] at h
    rw [hb, hΛ, curveLinkingNumber, ← h, mul_div_assoc, div_self (by positivity), mul_one,
      round_intCast]
  have h1 : linkingHom hK hp (P y) (FundamentalGroup.map P y γ) =
      linkingHom hK hp (P x₀) (FundamentalGroup.map P x₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ)) := by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, linkingHom_mulEquivOfPath]
  rw [h1, ← hΛ]
  conv_lhs => rw [← b.sum_repr (Additive.ofMul _), map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hbasis, smul_eq_mul]

/-- Loops off a Seifert surface of a knot do not link the knot. -/
theorem componentLinkingHom_map_eq_one_of_notMem
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsSeifertSurface K F) {Y : Type*} [TopologicalSpace Y] (i : C(Y, K.complement))
    (hi : ∀ y, (i y : EuclideanSpace ℝ (Fin 3)) ∉ F) (y : Y) (γ : FundamentalGroup Y y) :
    K.componentLinkingHom 0 (i y) (FundamentalGroup.map i y γ) = 1 := by
  obtain ⟨⟨g, hType⟩, hint, hedge⟩ := hK
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hCF : K.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hmem : ∀ t, K 0 t ∈ F := fun t => hCF (mem_iUnion.2 ⟨0, t, rfl⟩)
  let i' : C(Y, ↥(cutOpen F K.carrier)) :=
    ⟨fun y => ⟨⟨(i y : EuclideanSpace ℝ (Fin 3)), (i y).2⟩, hi y⟩,
      ((continuous_subtype_val.comp i.continuous).subtype_mk _).subtype_mk _⟩
  have hrw : ∀ w : FundamentalGroup ↥(cutOpen F K.carrier) (i' y),
      linkingHom ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0)
        (cutOpenToCompl K.carrier hmem (i' y))
        (FundamentalGroup.map (cutOpenToCompl K.carrier hmem) (i' y) w) = 1 := by
    intro w
    obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (X := F)
      (f := fun t => (⟨K 0 t, hmem t⟩ : F))
      ((K.contDiff 0).continuous.subtype_mk _) (fun t => Subtype.ext (K.periodic 0 t))
    have hdval : ∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K 0 t :=
      fun t => congrArg Subtype.val (hd t)
    obtain ⟨Ψ, hΨ⟩ := exists_addMonoidHom_toAdd_linkingHom hF hCF (d 1) (i' y) w
    have hrep : FundamentalGroup.RepresentsLoop
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop d))) d :=
      FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl
    have h0 : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (FundamentalGroup.circleLoop d))) = 1 :=
      IsSeifertSurface.abelianization_eq_one ⟨⟨g, hType⟩, hint, hedge⟩ _ fun t => by
        show (d (Circle.exp (2 * Real.pi * (t : ℝ))) : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier
        rw [hdval]
        exact mem_iUnion.2 ⟨0, _, rfl⟩
    have hK1 : ContDiff ℝ 1 fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
      rw [funext hdval]
      exact (K.contDiff 0).of_le ENat.LEInfty.out
    have h := hΨ d hK1 (fun t => by simp only [Circle.periodic_exp t])
      (fun t => (d (Circle.exp t)).2) _ hrep
    rw [h0] at h
    have hz : Ψ (Additive.ofMul (1 : Abelianization (FundamentalGroup F (d 1)))) = 0 := map_zero Ψ
    rw [hz] at h
    have key : ∀ (c : ℝ → EuclideanSpace ℝ (Fin 3)) (h1 : ContDiff ℝ 1 c)
        (h2 : Function.Periodic c (2 * Real.pi)) (h3 : ∀ t, c t ∈ F), c = K 0 →
        Multiplicative.toAdd (linkingHom h1 h2 (cutOpenToCompl K.carrier h3 (i' y))
          (FundamentalGroup.map (cutOpenToCompl K.carrier h3) (i' y) w)) = 0 →
        linkingHom ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0)
          (cutOpenToCompl K.carrier hmem (i' y))
          (FundamentalGroup.map (cutOpenToCompl K.carrier hmem) (i' y) w) = 1 := by
      rintro c h1 h2 h3 rfl h4
      exact toAdd_eq_zero.1 h4
    exact key _ hK1 _ _ (funext hdval) h.symm
  have h2 := Link.linkingHom_cutOpenToCompl_eq_componentLinkingHom K 0
    (F := F) (K := K 0) (fun _ => rfl) ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0)
    hmem (i' y) (FundamentalGroup.map i' y γ)
  rw [hrw] at h2
  rw [h2]
  induction γ using Quotient.inductionOn with
  | _ p => rfl

/-- A homomorphism from the group of a knot to a commutative group kills the elements of linking
number `0` with the knot. -/
theorem map_eq_one_of_componentLinkingHom_eq_one
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {u : K.complement} {A : Type*} [CommGroup A]
    (ψ : FundamentalGroup K.complement u →* A) {g : FundamentalGroup K.complement u}
    (hg : K.componentLinkingHom 0 u g = 1) : ψ g = 1 := by
  have hcyc : IsCyclic (Abelianization (FundamentalGroup K.complement u)) := by
    let e : K.complement ≃ₜ ↥(range (K 0))ᶜ :=
      Homeomorph.setCongr (by rw [← carrier_eq_range_of_knot]; rfl)
    have h := isCyclic_abelianization_fundamentalGroup_compl_range K (e u)
    let f := (MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) u)
      (FundamentalGroup.map_homeomorph_bijective e u)).abelianizationCongr
    exact isCyclic_of_surjective f.symm f.symm.surjective
  obtain ⟨z, hz⟩ := hcyc.exists_generator
  obtain ⟨z', rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨μ, hμ, -⟩ := K.exists_forall_componentLinkingHom_eq u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz (Abelianization.of g))
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hz (Abelianization.of (μ 0)))
  have hval : ∀ (x : FundamentalGroup K.complement u) (m : ℤ),
      (Abelianization.of z') ^ m = Abelianization.of x →
        ψ x = ψ z' ^ m ∧ K.componentLinkingHom 0 u x = K.componentLinkingHom 0 u z' ^ m := by
    intro x m hm
    have h := congrArg (Abelianization.lift ψ) hm
    have h' := congrArg (Abelianization.lift (K.componentLinkingHom 0 u)) hm
    rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h h'
    exact ⟨h.symm, h'.symm⟩
  have h1 := (hval g k hk).2
  have h2 := (hval (μ 0) l hl).2
  rw [hg] at h1
  have hne : Multiplicative.toAdd (K.componentLinkingHom 0 u z') ≠ 0 := by
    intro h0
    rcases hμ 0 with h | h <;>
    · rw [h] at h2
      have := congrArg Multiplicative.toAdd h2
      rw [toAdd_zpow, h0, smul_zero, toAdd_ofAdd] at this
      norm_num at this
  have hk0 : k = 0 := by
    have := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, eq_comm, mul_eq_zero] at this
    exact this.resolve_right hne
  rw [(hval g k hk).1, hk0, zpow_zero]

end Knot
