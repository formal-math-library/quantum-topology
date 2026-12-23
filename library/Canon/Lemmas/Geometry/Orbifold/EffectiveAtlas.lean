/-
Symplectic orbifolds with effective charts.
-/
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Lemmas.Geometry.Orbifold.TransitionUnique

/-!
# Effective symplectic orbifolds

Satake takes the charts `Ũ / Γ` of an orbifold with `Ũ` connected and `Γ` acting effectively, and
relates them by smooth open embeddings `Ũ → Ũ'` over the space.  Such an embedding is equivariant
along a homomorphism of the groups, which it determines and which need not be given.

## Main results

* `TopologicalOrbifold.Chart.exists_transition_lift_eq`: the homomorphism.
* `exists_symplecticOrbifoldAtlas_iff`: symplectic orbifolds in Satake's sense.
-/

open scoped Manifold ContDiff
open TopologicalSpace Topology Set Function

universe u

namespace TopologicalOrbifold.Chart

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {c d : Chart n X}

/-- In a connected chart on which the group acts effectively, elements of the group that agree on a
nonempty open set are equal. -/
theorem eq_of_smul_eq [PreconnectedSpace c.cover] [FaithfulSMul c.Γ c.cover] {g h : c.Γ}
    {U : Set c.cover} (hU : IsOpen U) (hne : U.Nonempty) (hgh : ∀ x ∈ U, g • x = h • x) :
    g = h := by
  have hint := ComplementaryLemmas.Newman.isClopen_interior_fixedBy (M := c.cover)
    (ComplementaryLemmas.OrbifoldIsotropy.exists_openPartialHomeomorph c) (h⁻¹ * g)
  have huniv := hint.eq_univ (hne.mono (interior_maximal (fun x hx => by
    rw [MulAction.mem_fixedBy, mul_smul, hgh x hx, inv_smul_smul]) hU))
  refine FaithfulSMul.eq_of_smul_eq_smul (α := c.cover) fun x => ?_
  have hx : x ∈ MulAction.fixedBy c.cover (h⁻¹ * g) := interior_subset (huniv ▸ mem_univ x)
  rwa [MulAction.mem_fixedBy, mul_smul, inv_smul_eq_iff] at hx

variable [ConnectedSpace c.cover] [FaithfulSMul c.Γ c.cover] [PreconnectedSpace d.cover]
  [FaithfulSMul d.Γ d.cover]

/-- **Embeddings of effective charts are transitions.** -/
theorem exists_transition_lift_eq {a : c.cover → d.cover} (ha : IsEmbedding a)
    (hp : ∀ x, d.proj (a x) = c.proj x) : ∃ t : c.Transition d, t.lift = a := by
  have hopen : IsOpen (range a) := (isOpenMap_of_isEmbedding ha).isOpen_range
  have huniq : ∀ {δ δ' : d.Γ}, (∀ x, δ • a x = δ' • a x) → δ = δ' := fun h =>
    eq_of_smul_eq hopen (range_nonempty a) (forall_mem_range.2 h)
  have hproj : ∀ (g : c.Γ) (x : c.cover), c.proj (g • x) = c.proj x := fun g x =>
    congrArg (fun q => (c.φ.symm q : X)) (Quotient.sound ⟨g, rfl⟩)
  have hsmul : ∀ g : c.Γ, ∃ δ : d.Γ, ∀ x, a (g • x) = δ • a x := fun g =>
    exists_eq_smul ha (ha.comp (Homeomorph.smul g).isEmbedding) hp fun x =>
      (hp _).trans (hproj g x)
  choose f hf using hsmul
  refine ⟨{ f := MonoidHom.mk' f fun g h => huniq fun x => ?_, injective_f := fun g h e => ?_,
            lift := a, isEmbedding_lift := ha, map_smul := hf, proj_lift := hp }, rfl⟩
  · rw [← hf, mul_smul, mul_smul, hf, hf]
  · refine FaithfulSMul.eq_of_smul_eq_smul (α := c.cover) fun x => ha.injective ?_
    exact (hf g x).trans ((congrArg (· • a x) (show f g = f h from e)).trans (hf h x).symm)

omit [FaithfulSMul c.Γ c.cover] [ConnectedSpace c.cover] in
/-- A transition to an effective chart identifies the isotropy groups. -/
theorem nonempty_stabilizer_mulEquiv_lift (t : c.Transition d) (x : c.cover) :
    Nonempty (MulAction.stabilizer c.Γ x ≃* MulAction.stabilizer d.Γ (t.lift x)) := by
  refine ⟨MulEquiv.ofBijective ((t.f.comp (MulAction.stabilizer c.Γ x).subtype).codRestrict _
    fun g => (t.map_smul g x).symm.trans (congrArg t.lift g.2)) ⟨fun g h e => Subtype.ext
      (t.injective_f (congrArg Subtype.val e)), fun ⟨δ, hδ⟩ => ?_⟩⟩
  obtain ⟨g, hg, h⟩ := ComplementaryLemmas.OrbifoldIsotropy.exists_eventually_smul_eq t x δ hδ
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 h
  exact ⟨⟨g, hg⟩, Subtype.ext (eq_of_smul_eq hUo ⟨_, hxU⟩ fun z hz => hU hz).symm⟩

end TopologicalOrbifold.Chart

open TopologicalOrbifold

/-- A map that pulls one symplectic form back to another has bijective differentials, when both
manifolds have the same dimension. -/
theorem SymplecticForm.bijective_mfderiv_of_pullback {n : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} {σ : SymplecticForm (𝓡 n) U}
    {τ : SymplecticForm (𝓡 n) V} {a : U → V}
    (h : Manifold.pullback (𝓡 n) (𝓡 n) a τ.toFun = σ.toFun) (x : U) :
    Bijective (mfderiv (𝓡 n) (𝓡 n) a x) := by
  have hinj : Injective (mfderiv (𝓡 n) (𝓡 n) a x) :=
    (injective_iff_map_eq_zero _).2 fun u hu => σ.nondegenerate x u fun w => by
      rw [← h, Manifold.pullback_apply]
      exact (τ.toFun (a x)).map_coord_zero 0 hu
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) a x
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

/-- **Symplectic orbifolds in Satake's sense.**  Let `C` be a set of charts `Ũ / Γ` of a Hausdorff
space with `Ũ` connected and `Γ` acting effectively, and let `σ` be symplectic forms on the `Ũ`.
This is a symplectic orbifold exactly when the charts cover the space, their groups act by
symplectic diffeomorphisms, and round each point of two charts there is a third one with symplectic
open embeddings `a` and `b` over the space into the two. -/
theorem exists_symplecticOrbifoldAtlas_iff {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set (Chart n X)} (hC : ∀ c ∈ C, ConnectedSpace c.cover ∧ FaithfulSMul c.Γ c.cover)
    (σ : ∀ c : C, SymplecticForm (𝓡 n) c.1.cover) :
    (∃ A : SymplecticOrbifoldAtlas n X, A.charts = C ∧ ∀ c h, A.form c.1 h = σ c) ↔
      (∀ x, ∃ c ∈ C, x ∈ c.domain) ∧
      (∀ (c : C) (γ : c.1.Γ), ContMDiff (𝓡 n) (𝓡 n) ∞ (fun v : c.1.cover => γ • v) ∧
        Manifold.pullback (𝓡 n) (𝓡 n) (fun v : c.1.cover => γ • v) (σ c).toFun = (σ c).toFun) ∧
      ∀ (c d : C) (x : X), x ∈ c.1.domain → x ∈ d.1.domain → ∃ e : C, x ∈ e.1.domain ∧
        ∃ (a : e.1.cover → c.1.cover) (b : e.1.cover → d.1.cover),
          (IsOpenEmbedding a ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ a ∧ (∀ v, c.1.proj (a v) = e.1.proj v) ∧
            Manifold.pullback (𝓡 n) (𝓡 n) a (σ c).toFun = (σ e).toFun) ∧
          IsOpenEmbedding b ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ b ∧ (∀ v, d.1.proj (b v) = e.1.proj v) ∧
            Manifold.pullback (𝓡 n) (𝓡 n) b (σ d).toFun = (σ e).toFun := by
  constructor
  · rintro ⟨A, rfl, hA⟩
    have hopen : ∀ {c d : Chart n X} (s : c.Transition d), IsOpenEmbedding s.lift := fun s =>
      ⟨s.isEmbedding_lift, (Chart.isOpenMap_of_isEmbedding s.isEmbedding_lift).isOpen_range⟩
    refine ⟨A.exists_mem_domain, fun c γ => ⟨A.contMDiff_smul c c.2 γ, ?_⟩, fun c d x hc hd => ?_⟩
    · rw [← hA c c.2]
      exact A.pullback_smul c c.2 γ
    · obtain ⟨e, he, hx, s, t, ⟨hs, -, hsσ⟩, ht, -, htσ⟩ := A.compatible c c.2 d d.2 x hc hd
      rw [hA, hA ⟨e, he⟩] at hsσ htσ
      exact ⟨⟨e, he⟩, hx, s.lift, t.lift, ⟨hopen s, hs, s.proj_lift, hsσ⟩, hopen t, ht, t.proj_lift,
        htσ⟩
  · rintro ⟨hcov, hact, hcomp⟩
    have key : ∀ (c d : C) (x : X), x ∈ c.1.domain → x ∈ d.1.domain → ∃ e : C, x ∈ e.1.domain ∧
        ∃ (s : e.1.Transition c) (t : e.1.Transition d),
          (ContMDiff (𝓡 n) (𝓡 n) ∞ s.lift ∧
            Manifold.pullback (𝓡 n) (𝓡 n) s.lift (σ c).toFun = (σ e).toFun) ∧
          ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift ∧
            Manifold.pullback (𝓡 n) (𝓡 n) t.lift (σ d).toFun = (σ e).toFun := by
      intro c d x hc hd
      obtain ⟨e, hx, a, b, ⟨ha, hac, hap, haσ⟩, hb, hbc, hbp, hbσ⟩ := hcomp c d x hc hd
      obtain ⟨_, _⟩ := hC c c.2
      obtain ⟨_, _⟩ := hC d d.2
      obtain ⟨_, _⟩ := hC e e.2
      obtain ⟨s, rfl⟩ := Chart.exists_transition_lift_eq ha.isEmbedding hap
      obtain ⟨t, rfl⟩ := Chart.exists_transition_lift_eq hb.isEmbedding hbp
      exact ⟨e, hx, s, t, ⟨hac, haσ⟩, hbc, hbσ⟩
    refine ⟨{ t2Space := ‹_›, charts := C, exists_mem_domain := hcov,
              form := fun c hc => σ ⟨c, hc⟩,
              contMDiff_smul := fun c hc γ => (hact ⟨c, hc⟩ γ).1,
              pullback_smul := fun c hc γ => (hact ⟨c, hc⟩ γ).2,
              compatible := fun c hc d hd x hx hx' => ?_,
              isotropy := fun c hc d hd v w h => ?_ }, rfl, fun _ _ => rfl⟩
    · obtain ⟨e, hx, s, t, ⟨hs, hsσ⟩, ht, htσ⟩ := key ⟨c, hc⟩ ⟨d, hd⟩ x hx hx'
      exact ⟨e, e.2, hx, s, t, ⟨hs, SymplecticForm.bijective_mfderiv_of_pullback hsσ, hsσ⟩, ht,
        SymplecticForm.bijective_mfderiv_of_pullback htσ, htσ⟩
    · obtain ⟨_, _⟩ := hC c hc
      obtain ⟨_, _⟩ := hC d hd
      obtain ⟨e, hx, s, t, -, -⟩ := key ⟨c, hc⟩ ⟨d, hd⟩ (c.proj v) (c.φ.symm _).2
        (h ▸ (d.φ.symm _).2)
      obtain ⟨u, hu⟩ := Quotient.exists_rep (e.1.φ ⟨_, hx⟩)
      have hu' : e.1.proj u = c.proj v := congrArg Subtype.val (e.1.φ.symm_apply_eq.2 hu)
      obtain ⟨i⟩ := Chart.nonempty_stabilizer_mulEquiv_lift s u
      obtain ⟨j⟩ := Chart.nonempty_stabilizer_mulEquiv_lift t u
      obtain ⟨k⟩ := Chart.nonempty_stabilizer_mulEquiv c ((s.proj_lift u).trans hu').symm
      obtain ⟨l⟩ := Chart.nonempty_stabilizer_mulEquiv d ((t.proj_lift u).trans (hu'.trans h))
      exact ⟨((k.trans i.symm).trans j).trans l⟩
