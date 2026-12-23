/-
Regular differentials of a glued stable curve.
-/
import Canon.Lemmas.GromovWitten.Hodge.Dimension
import Canon.Lemmas.GromovWitten.Hodge.Restriction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# Regular differentials of a glued stable curve

Regular differentials of the pieces of a gluing have no residues at the marked points, so they glue
to a regular differential of the glued curve without residues at the new nodes, and all
differentials without residues there arise in this way.  When the genera add up these are all
differentials; when two marked points of one curve are glued they are the kernel of the residue at
the new node.

## Main definitions

* `RiemannSurface.IsGluingMap`: maps that show a stable curve as a gluing of others.
* `RiemannSurface.glueForms`: gluing of regular differentials.

## Main results

* `RiemannSurface.mem_range_glueForms_iff`: the differentials without residues at the new nodes.
* `RiemannSurface.glueForms_bijective`: the separating case.
* `RiemannSurface.exists_residue_join`: the non-separating case.
* `RiemannSurface.regularMap_glueForms`: gluing commutes with isomorphisms.
-/

open Filter Set Topology Function Module StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {g n : ℕ} {C D : StableNodalCurve g n} {ι : Type} {gs ns : ι → ℕ}

/-- The maps `i v` show the stable curve `C` as a gluing of the stable curves `Cs v` along the pairs
`joins` of marked points. -/
structure IsGluingMap (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (gs v) (ns v))
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (i : ∀ v, (Cs v).carrier → C.carrier) : Prop where
  /-- The maps are holomorphic. -/
  mdifferentiable : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v)
  /-- The maps are open embeddings. -/
  isOpenEmbedding : ∀ v, IsOpenEmbedding (i v)
  /-- Each point of the normalisation comes from one point of one piece. -/
  bijective : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2
  /-- The nodes are those of the pieces and one for each pair of glued marked points. -/
  nodePairs_eq : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
    Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins

variable {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {i : ∀ v, (Cs v).carrier → C.carrier}

/-- A gluing comes with gluing maps. -/
theorem _root_.StableNodalCurve.IsGluing.exists_isGluingMap {leg : Fin n → Σ v, Fin (ns v)}
    (h : C.IsGluing Cs joins leg) : ∃ i, IsGluingMap C Cs joins i ∧
      ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2) := by
  obtain ⟨-, i, h1, h2, h3, h4⟩ := h
  exact ⟨i, ⟨fun v => (h1 v).1, fun v => (h1 v).2, h2, h3⟩, h4⟩

namespace IsGluingMap

/-- The branches of a glued curve. -/
theorem branchSet_eq (h : IsGluingMap C Cs joins i) :
    C.branchSet = (⋃ v, i v '' (Cs v).branchSet) ∪
      (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' {p | ∃ z ∈ joins, p ∈ z} := by
  rw [← branches_eq_of_partition, ← h.nodePairs_eq]
  exact Set.ext fun x => mem_branchSet_iff

/-- Branches of the pieces are branches. -/
theorem apply_mem_branchSet (h : IsGluingMap C Cs joins i) {v : ι} {y : (Cs v).carrier}
    (hy : y ∈ (Cs v).branchSet) : i v y ∈ C.branchSet :=
  h.branchSet_eq ▸ Or.inl (mem_iUnion_of_mem v (mem_image_of_mem _ hy))

/-- A regular differential has no residue at a marked point. -/
theorem _root_.StableNodalCurve.hasSimpleResidue_mark (C : StableNodalCurve g n)
    (θ : regularOneForms C.node) (j : Fin n) :
    HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (C.mark j) 0 :=
  hasSimpleResidue_of_notMem θ.2 (mark_notMem_branchSet C j)

/-- Differentials of the pieces have opposite residues at the branches of each node. -/
theorem exists_opposite_residues (h : IsGluingMap C Cs joins i)
    (η : ∀ v, regularOneForms (Cs v).node) {v v' : ι} {y : (Cs v).carrier} {y' : (Cs v').carrier}
    (hn : s(i v y, i v' y') ∈ C.nodePairs) :
    ∃ r, HasSimpleResidue (η v : atlas ℂ (Cs v).carrier → ℂ → ℂ) y r ∧
      HasSimpleResidue (η v' : atlas ℂ (Cs v').carrier → ℂ → ℂ) y' (-r) := by
  have key : ∀ {w u : ι} {x : (Cs w).carrier} {x' : (Cs u).carrier} {r : ℂ}, i w x = i u x' →
      HasSimpleResidue (η w : atlas ℂ (Cs w).carrier → ℂ → ℂ) x r →
        HasSimpleResidue (η u : atlas ℂ (Cs u).carrier → ℂ → ℂ) x' r := fun {w u x x' r} h1 h2 => by
    cases h.bijective.1 (a₁ := ⟨w, x⟩) (a₂ := ⟨u, x'⟩) h1
    exact h2
  rw [h.nodePairs_eq] at hn
  rcases hn with hn | ⟨⟨p, q⟩, -, hz⟩
  · obtain ⟨w, _, ⟨l, rfl⟩, hz⟩ := mem_iUnion.1 hn
    obtain ⟨r, h1, h2⟩ := (η w).2.2 l
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Sym2.eq_iff.1 hz
    · exact ⟨r, key h3 h1, key h4 h2⟩
    · exact ⟨-r, key h4 h2, key h3 (by rwa [neg_neg])⟩
  · have h0 := fun p : Σ v, Fin (ns v) => (Cs p.1).hasSimpleResidue_mark (η p.1) p.2
    refine ⟨0, ?_⟩
    rw [neg_zero]
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Sym2.eq_iff.1 hz
    · exact ⟨key h3 (h0 p), key h4 (h0 q)⟩
    · exact ⟨key h4 (h0 q), key h3 (h0 p)⟩

/-- Differentials of the pieces glue. -/
theorem exists_forall_isPullbackAt (h : IsGluingMap C Cs joins i)
    (η : ∀ v, regularOneForms (Cs v).node) :
    ∃ θ : regularOneForms C.node, ∀ v y, i v y ∉ C.branchSet →
      IsPullbackAt (i v) (η v : atlas ℂ (Cs v).carrier → ℂ → ℂ)
        (θ : atlas ℂ C.carrier → ℂ → ℂ) y :=
  RiemannSurface.exists_forall_isPullbackAt h.mdifferentiable h.isOpenEmbedding h.bijective η
    (fun _ _ => h.apply_mem_branchSet) fun k _ _ _ _ h1 h2 =>
      h.exists_opposite_residues η (by rw [h1, h2]; exact mem_range_self k)

/-- A differential of the glued curve is determined by its pull-backs to the pieces. -/
theorem eq_of_isPullbackAt (h : IsGluingMap C Cs joins i) {η : ∀ v, atlas ℂ (Cs v).carrier → ℂ → ℂ}
    {θ θ' : regularOneForms C.node} (hθ : ∀ v y, i v y ∉ C.branchSet →
      IsPullbackAt (i v) (η v) (θ : atlas ℂ C.carrier → ℂ → ℂ) y)
    (hθ' : ∀ v y, i v y ∉ C.branchSet →
      IsPullbackAt (i v) (η v) (θ' : atlas ℂ C.carrier → ℂ → ℂ) y) : θ = θ' :=
  regularOneForms_ext_of_finite (finite_branchSet C) fun x hx => by
    obtain ⟨⟨v, y⟩, rfl⟩ := h.bijective.2 x
    exact (hθ v y hx).coefficient_eq_coefficient (h.mdifferentiable v) (h.isOpenEmbedding v)
      (hθ' v y hx)

end IsGluingMap

/-- **Gluing of differentials**: the regular differentials of the pieces give one of the glued
curve, without residues at the new nodes. -/
def glueForms (h : IsGluingMap C Cs joins i) :
    (∀ v, regularOneForms (Cs v).node) →ₗ[ℂ] regularOneForms C.node where
  toFun η := (h.exists_forall_isPullbackAt η).choose
  map_add' η η' := h.eq_of_isPullbackAt (h.exists_forall_isPullbackAt (η + η')).choose_spec
    fun v y hy => ((h.exists_forall_isPullbackAt η).choose_spec v y hy).add
      ((h.exists_forall_isPullbackAt η').choose_spec v y hy)
  map_smul' c η := h.eq_of_isPullbackAt (h.exists_forall_isPullbackAt (c • η)).choose_spec
    fun v y hy => ((h.exists_forall_isPullbackAt η).choose_spec v y hy).smul c

/-- The glued differential pulls back to those of the pieces. -/
theorem isPullbackAt_glueForms (h : IsGluingMap C Cs joins i) (η : ∀ v, regularOneForms (Cs v).node)
    {v : ι} {y : (Cs v).carrier} (hy : i v y ∉ C.branchSet) :
    IsPullbackAt (i v) (η v : atlas ℂ (Cs v).carrier → ℂ → ℂ)
      (glueForms h η : atlas ℂ C.carrier → ℂ → ℂ) y :=
  (h.exists_forall_isPullbackAt η).choose_spec v y hy

/-- The glued differential has the residues of those of the pieces. -/
theorem hasSimpleResidue_glueForms_iff (h : IsGluingMap C Cs joins i)
    (η : ∀ v, regularOneForms (Cs v).node) {v : ι} {y : (Cs v).carrier} {r : ℂ} :
    HasSimpleResidue (glueForms h η : atlas ℂ C.carrier → ℂ → ℂ) (i v y) r ↔
      HasSimpleResidue (η v : atlas ℂ (Cs v).carrier → ℂ → ℂ) y r := by
  refine (hasSimpleResidue_iff_of_isPullbackAt (h.mdifferentiable v) (h.isOpenEmbedding v) (η v).2
    (glueForms h η).2 ?_).symm
  filter_upwards [eventually_apply_notMem (h.isOpenEmbedding v) (finite_branchSet C) y] with y' hy'
    using isPullbackAt_glueForms h η hy'

/-- Gluing of differentials is injective. -/
theorem glueForms_injective (h : IsGluingMap C Cs joins i) : Injective (glueForms h) :=
  fun η η' hη => funext fun v => regularOneForms_ext_of_finite
    ((finite_branchSet C).preimage (h.isOpenEmbedding v).injective.injOn) fun y hy => by
      have h1 := isPullbackAt_glueForms h η hy
      rw [hη] at h1
      exact h1.trans (isPullbackAt_glueForms h η' hy).symm

/-- **The glued differentials** are those without residues at the new nodes. -/
theorem mem_range_glueForms_iff (h : IsGluingMap C Cs joins i) {θ : regularOneForms C.node} :
    θ ∈ LinearMap.range (glueForms h) ↔ ∀ z ∈ joins, ∀ p ∈ z,
      HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (i p.1 ((Cs p.1).mark p.2)) 0 := by
  constructor
  · rintro ⟨η, rfl⟩ z - p -
    exact (hasSimpleResidue_glueForms_iff h η).2 ((Cs p.1).hasSimpleResidue_mark _ p.2)
  · intro h0
    choose η hη using fun v => exists_isPullbackAt (nodeY := (Cs v).node) (h.mdifferentiable v)
      (h.isOpenEmbedding v) θ.2 (fun y hy => by
        by_cases hiy : i v y ∈ C.branchSet
        · rw [h.branchSet_eq] at hiy
          obtain hiy | ⟨p, ⟨z, hz, hpz⟩, hp⟩ := hiy
          · obtain ⟨w, y', hy', he⟩ := mem_iUnion.1 hiy
            cases h.bijective.1 (a₁ := ⟨w, y'⟩) (a₂ := ⟨v, y⟩) he
            exact (hy hy').elim
          · exact hp ▸ h0 z hz p hpz
        · exact hasSimpleResidue_of_notMem θ.2 hiy) fun k => by
        have hk : s(i v ((Cs v).node k).1, i v ((Cs v).node k).2) ∈ C.nodePairs := by
          rw [h.nodePairs_eq]
          exact Or.inl (mem_iUnion_of_mem v ⟨_, mem_range_self k, rfl⟩)
        obtain ⟨l, hl⟩ := hk
        obtain ⟨r, h1, h2⟩ := θ.2.2 l
        obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Sym2.eq_iff.1 hl
        · exact ⟨r, h3 ▸ h1, h4 ▸ h2⟩
        · exact ⟨-r, h4 ▸ h2, by rwa [neg_neg, ← h3]⟩
    exact ⟨η, h.eq_of_isPullbackAt (fun v y hy => isPullbackAt_glueForms h η hy) fun v y hy =>
      hη v y (fun hy' => hy (h.apply_mem_branchSet hy')) hy⟩

/-- Separating gluings and relabellings: when the genera of the pieces add up to that of the glued
curve, gluing of differentials is an isomorphism. -/
theorem glueForms_bijective [Fintype ι] (h : IsGluingMap C Cs joins i) (hg : ∑ v, gs v = g) :
    Bijective (glueForms h) := by
  have := C.compactSpace
  have := fun v => (Cs v).compactSpace
  refine ⟨glueForms_injective h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (glueForms_injective h)⟩
  rw [finrank_regularOneForms, finrank_pi_fintype, ← hg]
  exact Finset.sum_congr rfl fun v _ => finrank_regularOneForms _

/-- **Non-separating gluing**: there are differentials with a residue at the new node, and those
without residues there are the glued ones. -/
theorem exists_residue_join {g' m : ℕ} {C' : StableNodalCurve g' m} {a b : Fin m}
    {i : Unit → C'.carrier → C.carrier}
    (h : IsGluingMap (ι := Unit) C (fun _ => C') {s(⟨(), a⟩, ⟨(), b⟩)} i) (hg : g' + 1 = g) :
    ∃ r : regularOneForms C.node →ₗ[ℂ] ℂ, Surjective r ∧
      LinearMap.ker r = LinearMap.range (glueForms h) ∧ ∀ θ : regularOneForms C.node,
        HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (i () (C'.mark a)) (r θ) ∧
        HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (i () (C'.mark b)) (-r θ) := by
  have := C.compactSpace
  have := C'.compactSpace
  obtain ⟨k, hk⟩ : s(i () (C'.mark a), i () (C'.mark b)) ∈ C.nodePairs := by
    rw [h.nodePairs_eq]
    exact Or.inr ⟨_, rfl, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : regularOneForms C.node →ₗ[ℂ] ℂ, ∀ θ : regularOneForms C.node,
      HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (i () (C'.mark a)) (r θ) ∧
      HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (i () (C'.mark b)) (-r θ) := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
    · exact ⟨LinearMap.proj k ∘ₗ nodeResidues C.node, fun θ => by
        rw [← h1, ← h2]
        exact hasSimpleResidue_nodeResidues θ k⟩
    · exact ⟨-(LinearMap.proj k ∘ₗ nodeResidues C.node), fun θ => by
        rw [← h1, ← h2, LinearMap.neg_apply, neg_neg]
        exact (hasSimpleResidue_nodeResidues θ k).symm⟩
  have hker : LinearMap.ker r = LinearMap.range (glueForms h) := by
    ext θ
    rw [mem_range_glueForms_iff, LinearMap.mem_ker]
    refine ⟨fun h0 z hz p hp => ?_, fun h0 => (hr θ).1.unique (h0 _ rfl ⟨(), a⟩ (by simp))⟩
    obtain rfl | rfl := Sym2.mem_iff.1 (hz ▸ hp)
    · exact h0 ▸ (hr θ).1
    · have := (hr θ).2
      rwa [h0, neg_zero] at this
  refine ⟨r, LinearMap.surjective ?_, hker, hr⟩
  rintro rfl
  rw [LinearMap.ker_zero, eq_comm, LinearMap.range_eq_top] at hker
  have h1 := LinearEquiv.finrank_eq (.ofBijective _ ⟨glueForms_injective h, hker⟩)
  rw [finrank_regularOneForms, finrank_pi_fintype, Finset.univ_unique, Finset.sum_singleton,
    finrank_regularOneForms] at h1
  omega

/-- **Gluing of differentials commutes with isomorphisms.** -/
theorem regularMap_glueForms {Ds : ∀ v, StableNodalCurve (gs v) (ns v)}
    {k : ∀ v, (Ds v).carrier → D.carrier} (h : IsGluingMap C Cs joins i)
    (h' : IsGluingMap D Ds joins k) (φ : ∀ v, Biholomorph (Cs v).carrier (Ds v).carrier)
    (hφ : ∀ v, IsNodalIso (Cs v) (Ds v) (φ v)) {H : Biholomorph C.carrier D.carrier}
    (hH : IsNodalIso C D H) (hHi : ∀ v x, H.toEquiv (i v x) = k v ((φ v).toEquiv x))
    (η : ∀ v, regularOneForms (Cs v).node) :
    regularMap H hH (glueForms h η) = glueForms h' fun v => regularMap (φ v) (hφ v) (η v) := by
  refine h'.eq_of_isPullbackAt (fun v y hy => ?_) fun v y hy => isPullbackAt_glueForms h' _ hy
  obtain ⟨x, rfl⟩ := (φ v).toEquiv.surjective y
  have hx : i v x ∉ C.branchSet := fun hx => hy (hHi v x ▸ hH.mem_branches hx)
  exact (isPullbackAt_glueForms h η hx).map (hφ v) hH (h.mdifferentiable v) (h.isOpenEmbedding v)
    (h'.mdifferentiable v) (h'.isOpenEmbedding v) (fun x => (hHi v x).symm)
    (fun hx' => hx (h.apply_mem_branchSet hx')) hx

end RiemannSurface
