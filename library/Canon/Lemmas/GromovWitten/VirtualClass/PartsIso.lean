/-
Isomorphisms of disjoint unions of connected polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedIso
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSumGenus

/-!
# Isomorphisms of disjoint unions

An isomorphism of two disjoint unions of connected polar maps renumbers the parts, and it is an
isomorphism on each of them.  Conversely isomorphisms of the parts form one of the disjoint unions.

## Main results

* `GromovWitten.IsRootIso.exists_parts`
* `GromovWitten.exists_isRootIso_sum`
* `GromovWitten.IsGlued.exists_parts`
-/

open Function Set Topology Manifold StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open PolarMap VirtualClass

variable {a a' N N' : ℕ} {n : Fin a → ℕ} {n' : Fin a' → ℕ} {μ : ∀ v, Fin (n v) → ℕ}
  {μ' : ∀ v, Fin (n' v) → ℕ} {ν : Fin N → ℕ} {ν' : Fin N' → ℕ} {P : ∀ v, PolarMap (μ v)}
  {P' : ∀ v, PolarMap (μ' v)} {σ : (Σ v, Fin (n v)) ≃ Fin N} {σ' : (Σ v, Fin (n' v)) ≃ Fin N'}

/-- The nodes of a disjoint union that lie on one part. -/
theorem sym2Map_inSum_mem_nodePairs {v : Fin a} {z : Sym2 (P v).curve.carrier} :
    Sym2.map (inSum P σ v) z ∈ (sumCurve P σ).nodePairs ↔ z ∈ (P v).curve.nodePairs := by
  rw [nodePairs_sumCurve]
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨v, z, h, rfl⟩⟩
  obtain ⟨w, z', hz', h⟩ := mem_iUnion.1 h
  obtain rfl : w = v := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ z' := ⟨_, Sym2.out_fst_mem z'⟩
    have h1 : inSum P σ w x ∈ Sym2.map (inSum P σ v) z := h ▸ Sym2.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 h1
    exact (congrArg Sigma.fst hy).symm
  rwa [← Sym2.map.injective (injective_inSum P σ w) h]

/-- A biholomorphism that respects the nodes takes a connected part of a disjoint union into one
part. -/
theorem exists_part_eq {e : RiemannSurface.Biholomorph (sumCurve P σ).carrier
    (sumCurve P' σ').carrier}
    (he : Sym2.map e.toEquiv '' (sumCurve P σ).nodePairs = (sumCurve P' σ').nodePairs) (v : Fin a)
    (hv : ConnectedSpace (P v).curve.Glued) :
    ∃ w, ∀ x, ∃ y, e.toEquiv (inSum P σ v x) = inSum P' σ' w y := by
  let F : (P v).curve.carrier → Fin a' := fun x => (e.toEquiv (inSum P σ v x)).1
  have hF : Continuous F := by
    have h1 : Continuous fun p : (sumCurve P' σ').carrier => p.1 :=
      continuous_sigma fun _ => continuous_const
    exact h1.comp (e.mdifferentiable_toFun.continuous.comp
      (isOpenEmbedding_inSum P σ v).continuous)
  have hk : ∀ x y, (∃ k, (P v).curve.node k = (x, y)) → F x = F y := by
    rintro x y ⟨k, hk⟩
    have h1 : s(e.toEquiv (inSum P σ v x), e.toEquiv (inSum P σ v y)) ∈
        (sumCurve P' σ').nodePairs := by
      rw [← he, nodePairs_sumCurve]
      exact ⟨_, mem_iUnion.2 ⟨v, _, ⟨k, congrArg (fun p => s(p.1, p.2)) hk⟩, rfl⟩, rfl⟩
    rw [nodePairs_sumCurve] at h1
    obtain ⟨w, z, -, hz⟩ := mem_iUnion.1 h1
    have h2 : ∀ p ∈ s(e.toEquiv (inSum P σ v x), e.toEquiv (inSum P σ v y)), p.1 = w := by
      rw [← hz]
      intro p hp
      obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 hp
      rfl
    exact (h2 _ (Sym2.mem_mk_left _ _)).trans (h2 _ (Sym2.mem_mk_right _ _)).symm
  obtain ⟨q⟩ := hv.toNonempty
  have hc : ∀ q', Quot.lift F hk q' = Quot.lift F hk q := fun q' =>
    hv.toPreconnectedSpace.constant (continuous_quot_lift hk hF)
  refine ⟨Quot.lift F hk q, fun x => ?_⟩
  have h1 : F x = Quot.lift F hk q := hc (Quot.mk _ x)
  rw [← h1]
  exact ⟨_, rfl⟩

/-- A renumbering of all poles that respects a renumbering of the parts renumbers the poles of each
part. -/
theorem exists_equiv_of_fst_eq {A B : Type*} {X : A → Type*} {Y : B → Type*}
    (T : (Σ v, X v) ≃ Σ w, Y w) (ρ : A ≃ B) (h : ∀ p, (T p).1 = ρ p.1) (v : A) :
    ∃ s : X v ≃ Y (ρ v), ∀ i, T ⟨v, i⟩ = ⟨ρ v, s i⟩ := by
  have h1 : ∀ i, ∃ j, T ⟨v, i⟩ = ⟨ρ v, j⟩ := fun i => by
    have := h ⟨v, i⟩
    generalize T ⟨v, i⟩ = q at this
    obtain ⟨w, j⟩ := q
    obtain rfl : w = ρ v := this
    exact ⟨j, rfl⟩
  choose s hs using h1
  refine ⟨Equiv.ofBijective s ⟨fun i i' hi => ?_, fun j => ?_⟩, hs⟩
  · have := T.injective ((hs i).trans ((congrArg _ hi).trans (hs i').symm))
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  · obtain ⟨⟨w, i⟩, hi⟩ := T.surjective ⟨ρ v, j⟩
    obtain rfl : w = v := ρ.injective ((h ⟨w, i⟩).symm.trans (congrArg Sigma.fst hi))
    exact ⟨i, eq_of_heq (Sigma.mk.inj_iff.1 ((hs i).symm.trans hi)).2⟩

/-- **The parts of isomorphic disjoint unions.**  An isomorphism of two disjoint unions of connected
polar maps with roots comes from a renumbering `ρ` of the parts, from renumberings `s v` of their
poles and from isomorphisms of the parts. -/
theorem IsRootIso.exists_parts (hP : ∀ v, ConnectedSpace (P v).curve.Glued)
    (hP' : ∀ v, ConnectedSpace (P' v).curve.Glued) {hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i}
    {hσ' : ∀ v i, ν' (σ' ⟨v, i⟩) = μ' v i} {R : ℝ} (hR : 1 < R)
    {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier}
    {D' : ∀ v, Fin (n' v) → ℂ → (P' v).curve.carrier} {τ : Fin N ≃ Fin N'} {ζ : Fin N → ℂ}
    {e : RiemannSurface.Biholomorph (sumCurve P σ).carrier (sumCurve P' σ').carrier}
    (he : IsRootIso (PolarMap.sum P σ hσ) (PolarMap.sum P' σ' hσ') R (sumRoots P σ D)
      (sumRoots P' σ' D') τ ζ e) :
    ∃ ρ : Fin a ≃ Fin a', ∀ v, ∃ s : Fin (n v) ≃ Fin (n' (ρ v)),
      (∀ i, τ (σ ⟨v, i⟩) = σ' ⟨ρ v, s i⟩) ∧
        ∃ b, IsRootIso (P v) (P' (ρ v)) R (D v) (D' (ρ v)) s (fun i => ζ (σ ⟨v, i⟩)) b ∧
          ∀ x, e.toEquiv (inSum P σ v x) = inSum P' σ' (ρ v) (b.toEquiv x) := by
  -- the renumbering of the parts
  let e' : RiemannSurface.Biholomorph (sumCurve P' σ').carrier (sumCurve P σ).carrier :=
    ⟨e.toEquiv.symm, e.mdifferentiable_invFun, e.mdifferentiable_toFun⟩
  have he' : Sym2.map e'.toEquiv '' (sumCurve P' σ').nodePairs = (sumCurve P σ).nodePairs := by
    rw [← he.isMapIso.1, image_image]
    simp [Sym2.map_map, e']
  choose f f' hf using fun v => exists_part_eq he.isMapIso.1 v (hP v)
  choose g g' hg using fun v => exists_part_eq he' v (hP' v)
  have hgf : ∀ v, g (f v) = v := fun v => by
    obtain ⟨q⟩ := (hP v).toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    have h1 := hg (f v) (f' v x)
    rw [← hf] at h1
    exact (congrArg Sigma.fst ((e.toEquiv.symm_apply_apply _).symm.trans h1)).symm
  have hfg : ∀ v, f (g v) = v := fun v => by
    obtain ⟨q⟩ := (hP' v).toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    have h1 := hf (g v) (g' v x)
    rw [← hg] at h1
    exact (congrArg Sigma.fst ((e.toEquiv.apply_symm_apply _).symm.trans h1)).symm
  let ρ : Fin a ≃ Fin a' := ⟨f, g, hgf, hfg⟩
  refine ⟨ρ, fun v => ?_⟩
  -- the renumbering of the poles of a part
  have h0 : ∀ m, (0 : ℂ) ∈ rootDisc m R := fun m => by
    rw [mem_rootDisc, norm_zero]
    exact (pow_le_one₀ le_rfl zero_le_one).trans_lt hR
  have hroot : ∀ v i, ∀ u ∈ rootDisc (μ v i) R, e.toEquiv (inSum P σ v (D v i u)) =
      sumRoots P' σ' D' (τ (σ ⟨v, i⟩)) (ζ (σ ⟨v, i⟩) * u) := fun v i u hu => by
    have h1 := he.apply_root (σ ⟨v, i⟩) u (by rwa [hσ])
    rwa [sumRoots_apply] at h1
  have hT : ∀ p, ((σ.trans (τ.trans σ'.symm)) p).1 = ρ p.1 := by
    rintro ⟨v, i⟩
    have h1 := hroot v i 0 (h0 _)
    rw [hf] at h1
    exact (congrArg Sigma.fst h1).symm
  obtain ⟨s, hs⟩ := exists_equiv_of_fst_eq (σ.trans (τ.trans σ'.symm)) ρ hT v
  have hs' : ∀ i, τ (σ ⟨v, i⟩) = σ' ⟨ρ v, s i⟩ := fun i => by
    rw [← hs i]
    simp
  refine ⟨s, hs', ?_⟩
  -- the isomorphism of the parts
  let r : (P v).curve.carrier → (P' (ρ v)).curve.carrier → Prop := fun x y =>
    e.toEquiv (inSum P σ v x) = inSum P' σ' (ρ v) y
  have hr : ∀ y, ∃ x, r x y := fun y => by
    have h1 : (e.toEquiv.symm (inSum P' σ' (ρ v) y)).1 = v :=
      (congrArg Sigma.fst (hg (ρ v) y)).trans (hgf v)
    generalize hq : e.toEquiv.symm (inSum P' σ' (ρ v) y) = q at h1
    obtain ⟨w, x⟩ := q
    obtain rfl : w = v := h1
    exact ⟨x, (e.toEquiv.symm_apply_eq.1 hq).symm⟩
  have hrd : ∀ x, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (e.toEquiv ∘ inSum P σ v) x := fun x =>
    IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ (isLocalDiffeomorphAt_inSum P σ v x)
      (isLocalDiffeomorphAt_biholomorph e _)
  have hrx : ∀ x, IsGraphAt r x := fun x =>
    (isGraphAt_of_apply_eq isOpen_univ isOpen_univ (mem_univ x) (mem_univ (f' v x))
      ((hrd x).mdifferentiableAt (by simp)) (isLocalDiffeomorphAt_inSum P' σ' (ρ v) _)
      (hf v x)).mono fun _ _ h => h.2.2
  have hry : ∀ y, IsGraphAt (fun y x => r x y) y := fun y => by
    obtain ⟨x, hx⟩ := hr y
    exact (isGraphAt_of_apply_eq isOpen_univ isOpen_univ (mem_univ y) (mem_univ x)
      ((isLocalDiffeomorphAt_inSum P' σ' (ρ v) _).mdifferentiableAt (by simp)) (hrd x)
        hx.symm).mono fun _ _ h => h.2.2.symm
  obtain ⟨b, hb⟩ := exists_biholomorph_of_graph hrx hry fun x y x' y' (h : _ = _) (h' : _ = _) =>
    ⟨fun hx => injective_inSum P' σ' _ (h.symm.trans (hx ▸ h')), fun hy =>
      injective_inSum P σ _ (e.toEquiv.injective (h.trans (hy ▸ h'.symm)))⟩
  have hb' : ∀ x, e.toEquiv (inSum P σ v x) = inSum P' σ' (ρ v) (b.toEquiv x) := fun x => by
    rw [hb x _ (hf v x)]
    exact hf v x
  refine ⟨b, ⟨⟨?_, fun x => ?_⟩, fun i u hu => hb _ _ ?_⟩, hb'⟩
  · ext z
    obtain ⟨z, rfl⟩ : ∃ z', Sym2.map b.toEquiv z' = z :=
      ⟨Sym2.map b.toEquiv.symm z, by simp [Sym2.map_map]⟩
    rw [(Sym2.map.injective b.toEquiv.injective).mem_set_image,
      ← sym2Map_inSum_mem_nodePairs (σ := σ), ← sym2Map_inSum_mem_nodePairs (σ := σ'),
      ← he.isMapIso.1, Sym2.map_map, ← (Sym2.map.injective e.toEquiv.injective).mem_set_image,
      Sym2.map_map]
    exact iff_of_eq (congrArg (· ∈ _) (Sym2.map_congr fun x _ => hb' x))
  · have h1 := he.isMapIso.2 (inSum P σ v x)
    rw [hb'] at h1
    exact h1
  · refine (hroot v i u hu).trans ?_
    rw [hs', sumRoots_apply]

/-- **Isomorphic parts give isomorphic disjoint unions.** -/
theorem exists_isRootIso_sum {hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i}
    {hσ' : ∀ v i, ν' (σ' ⟨v, i⟩) = μ' v i} {R : ℝ}
    {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier}
    {D' : ∀ v, Fin (n' v) → ℂ → (P' v).curve.carrier} {τ : Fin N ≃ Fin N'} {ζ : Fin N → ℂ}
    {ρ : Fin a ≃ Fin a'} {s : ∀ v, Fin (n v) ≃ Fin (n' (ρ v))}
    (hs : ∀ v i, τ (σ ⟨v, i⟩) = σ' ⟨ρ v, s v i⟩)
    {c : ∀ v, RiemannSurface.Biholomorph (P v).curve.carrier (P' (ρ v)).curve.carrier}
    (hc : ∀ v, IsRootIso (P v) (P' (ρ v)) R (D v) (D' (ρ v)) (s v) (fun i => ζ (σ ⟨v, i⟩)) (c v)) :
    ∃ e, IsRootIso (PolarMap.sum P σ hσ) (PolarMap.sum P' σ' hσ') R (sumRoots P σ D)
      (sumRoots P' σ' D') τ ζ e ∧
        ∀ v x, e.toEquiv (inSum P σ v x) = inSum P' σ' (ρ v) ((c v).toEquiv x) := by
  let r : (sumCurve P σ).carrier → (sumCurve P' σ').carrier → Prop := fun p q =>
    ∃ v x, inSum P σ v x = p ∧ inSum P' σ' (ρ v) ((c v).toEquiv x) = q
  have h1 : ∀ v x, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (inSum P' σ' (ρ v) ∘ (c v).toEquiv) x :=
    fun v x => IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ (isLocalDiffeomorphAt_biholomorph (c v) x)
      (isLocalDiffeomorphAt_inSum P' σ' (ρ v) _)
  obtain ⟨e, he⟩ := exists_biholomorph_of_graph (r := r) (fun p => by
    obtain ⟨v, x⟩ := p
    exact (isGraphAt_of_parametrisation isOpen_univ (mem_univ x)
      (isLocalDiffeomorphAt_inSum P σ v x) ((h1 v x).mdifferentiableAt (by simp))).mono
        fun _ _ ⟨x, _, h⟩ => ⟨v, x, h⟩) (fun q => by
    obtain ⟨w, y⟩ := q
    obtain ⟨v, rfl⟩ := ρ.surjective w
    obtain ⟨x, rfl⟩ := (c v).toEquiv.surjective y
    exact (isGraphAt_of_parametrisation isOpen_univ (mem_univ x) (h1 v x)
      ((isLocalDiffeomorphAt_inSum P σ v x).mdifferentiableAt (by simp))).mono
        fun _ _ ⟨x, _, h⟩ => ⟨v, x, h.2, h.1⟩) (by
    rintro _ _ _ _ ⟨v, x, rfl, rfl⟩ ⟨w, y, rfl, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : v = w := congrArg Sigma.fst h
      rw [injective_inSum P σ v h]
    · obtain rfl : v = w := ρ.injective (congrArg Sigma.fst h)
      rw [(c v).toEquiv.injective (injective_inSum P' σ' _ h)])
  have he' : ∀ v x, e.toEquiv (inSum P σ v x) = inSum P' σ' (ρ v) ((c v).toEquiv x) := fun v x =>
    he _ _ ⟨v, x, rfl, rfl⟩
  refine ⟨e, ⟨⟨?_, ?_⟩, fun k u hu => ?_⟩, he'⟩
  · change Sym2.map e.toEquiv '' (sumCurve P σ).nodePairs = (sumCurve P' σ').nodePairs
    rw [nodePairs_sumCurve, nodePairs_sumCurve, image_iUnion, ← ρ.surjective.iUnion_comp]
    refine iUnion_congr fun v => ?_
    rw [← (hc v).isMapIso.1, image_image, image_image]
    refine image_congr fun z _ => ?_
    rw [Sym2.map_map, Sym2.map_map]
    exact Sym2.map_congr fun x _ => he' v x
  · rintro ⟨v, x⟩
    exact (congrArg _ (he' v x)).trans ((hc v).isMapIso.2 x)
  · obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ] at hu
    rw [sumRoots_apply, he', hs, sumRoots_apply, (hc v).apply_root i u hu]

section Glued

variable {b b' : ℕ} {m : Fin b → ℕ} {m' : Fin b' → ℕ} {l : ∀ v, Fin (m v) → ℕ}
  {l' : ∀ v, Fin (m' v) → ℕ} {Q : ∀ v, PolarMap (l v)} {Q' : ∀ v, PolarMap (l' v)}
  {τ : (Σ v, Fin (m v)) ≃ Fin N} {τ' : (Σ v, Fin (m' v)) ≃ Fin N'}

/-- **The parts of the sides of a glued curve are unique.**  If a curve with a map is glued in two
ways, where each side is a disjoint union of connected polar maps, then the numbers of the circles
and of the parts differ by the renumberings `κ`, `ρ` and `ρ'`, and the parts are isomorphic, by
isomorphisms that take the roots to each other up to roots of unity. -/
theorem IsGlued.exists_parts {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ}
    (hP : ∀ v, ConnectedSpace (P v).curve.Glued) (hQ : ∀ v, ConnectedSpace (Q v).curve.Glued)
    (hP' : ∀ v, ConnectedSpace (P' v).curve.Glued) (hQ' : ∀ v, ConnectedSpace (Q' v).curve.Glued)
    {hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i} {hτ : ∀ v i, ν (τ ⟨v, i⟩) = l v i}
    {hσ' : ∀ v i, ν' (σ' ⟨v, i⟩) = μ' v i} {hτ' : ∀ v i, ν' (τ' ⟨v, i⟩) = l' v i} {R : ℝ}
    (hR : 1 < R) {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier}
    {E : ∀ v, Fin (m v) → ℂ → (Q v).curve.carrier}
    {D' : ∀ v, Fin (n' v) → ℂ → (P' v).curve.carrier}
    {E' : ∀ v, Fin (m' v) → ℂ → (Q' v).curve.carrier} (hD : ∀ v, (P v).IsRoots R (D v))
    (hE : ∀ v, (Q v).IsRoots R (E v)) (hD' : ∀ v, (P' v).IsRoots R (D' v))
    (hE' : ∀ v, (Q' v).IsRoots R (E' v)) {j : (sumCurve P σ).carrier → C.carrier}
    {k : (sumCurve Q τ).carrier → C.carrier} {j' : (sumCurve P' σ').carrier → C.carrier}
    {k' : (sumCurve Q' τ').carrier → C.carrier}
    (h : IsGlued f (PolarMap.sum P σ hσ) (PolarMap.sum Q τ hτ) R (sumRoots P σ D) (sumRoots Q τ E)
      j k)
    (h' : IsGlued f (PolarMap.sum P' σ' hσ') (PolarMap.sum Q' τ' hτ') R (sumRoots P' σ' D')
      (sumRoots Q' τ' E') j' k') :
    ∃ (κ : Fin N ≃ Fin N') (ζ : Fin N → ℂ) (ρ : Fin a ≃ Fin a') (ρ' : Fin b ≃ Fin b'),
      (∀ i, ν' (κ i) = ν i) ∧ (∀ i, ζ i ^ ν i = 1) ∧
      (∀ v, ∃ s : Fin (n v) ≃ Fin (n' (ρ v)), (∀ i, κ (σ ⟨v, i⟩) = σ' ⟨ρ v, s i⟩) ∧
        ∃ c, IsRootIso (P v) (P' (ρ v)) R (D v) (D' (ρ v)) s (fun i => ζ (σ ⟨v, i⟩)) c ∧
          ∀ x, (P v).toFun x ∈ sphereDisc R →
            j' (inSum P' σ' (ρ v) (c.toEquiv x)) = j (inSum P σ v x)) ∧
      ∀ v, ∃ s : Fin (m v) ≃ Fin (m' (ρ' v)), (∀ i, κ (τ ⟨v, i⟩) = τ' ⟨ρ' v, s i⟩) ∧
        ∃ c, IsRootIso (Q v) (Q' (ρ' v)) R (E v) (E' (ρ' v)) s (fun i => (ζ (τ ⟨v, i⟩))⁻¹) c ∧
          ∀ x, (Q v).toFun x ∈ sphereDisc R →
            k' (inSum Q' τ' (ρ' v) (c.toEquiv x)) = k (inSum Q τ v x) := by
  obtain ⟨κ, ζ, hκ, hζ, ⟨c, hc, hcj⟩, c', hc', hcj'⟩ := h.exists_isRootIso hR (isRoots_sum hσ hD)
    (isRoots_sum hτ hE) (isRoots_sum hσ' hD') (isRoots_sum hτ' hE') h'
  obtain ⟨ρ, hρ⟩ := hc.exists_parts hP hP' hR
  obtain ⟨ρ', hρ'⟩ := hc'.exists_parts hQ hQ' hR
  exact ⟨κ, ζ, ρ, ρ', hκ, hζ,
    fun v => (hρ v).imp fun _ h => h.imp_right fun h => h.imp fun _ h => h.imp_right fun h x hx =>
      (congrArg j' (h x)).symm.trans (hcj (inSum P σ v x) hx),
    fun v => (hρ' v).imp fun _ h => h.imp_right fun h => h.imp fun _ h => h.imp_right fun h x hx =>
      (congrArg k' (h x)).symm.trans (hcj' (inSum Q τ v x) hx)⟩

end Glued

end GromovWitten
