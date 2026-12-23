import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalCoords

/-!
# Embeddings of supermanifolds

## Main definitions

* `FurtherTheory.CSManifold.Hom.IsEmbedding`: embeddings of supermanifolds.

## Main results

* `FurtherTheory.CSManifold.Hom.IsEmbedding.existsUnique_comp_eq`: the morphisms that factor through
  an embedding.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N T : CSManifold.{u}}

/-- A morphism `g : N → M` is an embedding: it is one of the spaces, and every function on `N` is,
near each point, the pullback of a function on `M`. -/
def Hom.IsEmbedding (g : Hom N M) : Prop :=
  Topology.IsEmbedding g ∧ ∀ (V : Opens N.space) (b : N.functions V), ∀ x ∈ V,
    ∃ (W : Opens M.space) (h : Opens.comap g.toContinuousMap W ≤ V) (a : M.functions W),
      g x ∈ W ∧ g.pullback W a = N.restrict h b

theorem Hom.IsEmbedding.isEmbedding {g : Hom N M} (hg : g.IsEmbedding) : Topology.IsEmbedding g :=
  hg.1

theorem Hom.IsEmbedding.exists_pullback_eq {g : Hom N M} (hg : g.IsEmbedding) {V : Opens N.space}
    (b : N.functions V) (x : N.space) (hx : x ∈ V) : ∃ (W : Opens M.space)
      (h : Opens.comap g.toContinuousMap W ≤ V) (a : M.functions W),
        g x ∈ W ∧ g.pullback W a = N.restrict h b :=
  hg.2 V b x hx

/-- The composite of two embeddings is an embedding. -/
theorem Hom.IsEmbedding.comp {L : CSManifold.{u}} {g : Hom N M} {k : Hom L N} (hg : g.IsEmbedding)
    (hk : k.IsEmbedding) : (g.comp k).IsEmbedding := by
  refine ⟨hg.isEmbedding.comp hk.isEmbedding, fun V b x hx => ?_⟩
  obtain ⟨W, h, a, hxW, ha⟩ := hk.exists_pullback_eq b x hx
  obtain ⟨W', h', a', hxW', ha'⟩ := hg.exists_pullback_eq a (k x) hxW
  refine ⟨W', fun y hy => h (h' hy), a', hxW', (congrArg (k.pullback _) ha').trans ?_⟩
  exact (k.pullback_restrict h' a).trans ((congrArg (L.restrict _) ha).trans
    (L.restrict_restrict _ _ _))

/-- An isomorphism onto an open subset is an embedding. -/
theorem Hom.IsIsoOnto.isEmbedding {g : Hom N M} {U : Opens M.space} (hg : g.IsIsoOnto U) :
    g.IsEmbedding := by
  refine ⟨hg.isOpenEmbedding.1.isEmbedding, fun V b x hx => ?_⟩
  let W : Opens M.space := ⟨g '' V, hg.isOpenEmbedding.1.isOpenMap _ V.2⟩
  have hW : W ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact hg.1 y
  have hle : Opens.comap g.toContinuousMap W ≤ V := by
    rintro y ⟨z, hz, e⟩
    exact hg.isOpenEmbedding.1.injective e ▸ hz
  obtain ⟨a, ha⟩ := (hg.bijective_pullback hW).2 (N.restrict hle b)
  exact ⟨_, hle, a, ⟨x, hx, rfl⟩, ha⟩

section

variable {g : Hom N M} {f : Hom T M}

variable (g f) in
/-- Near each point the functions `b` and `c` are the pullbacks of the same function. -/
def SamePullback (b : N.functions ⊤) (c : T.functions ⊤) : Prop :=
  ∀ t, ∃ (W : Opens M.space) (a : M.functions W), f t ∈ W ∧
    g.pullback W a = N.restrict le_top b ∧ f.pullback W a = T.restrict le_top c

theorem SamePullback.map₂ {b b' : N.functions ⊤} {c c' : T.functions ⊤}
    (h : SamePullback g f b c) (h' : SamePullback g f b' c') (t : T.space) :
    ∃ (W : Opens M.space) (a a' : M.functions W), f t ∈ W ∧
      (g.pullback W a = N.restrict le_top b ∧ f.pullback W a = T.restrict le_top c) ∧
        g.pullback W a' = N.restrict le_top b' ∧ f.pullback W a' = T.restrict le_top c' := by
  obtain ⟨W, a, ht, ha, hc⟩ := h t
  obtain ⟨W', a', ht', ha', hc'⟩ := h' t
  refine ⟨W ⊓ W', M.restrict inf_le_left a, M.restrict inf_le_right a', ⟨ht, ht'⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [g.pullback_restrict, ha, N.restrict_restrict]
  · rw [f.pullback_restrict, hc, T.restrict_restrict]
  · rw [g.pullback_restrict, ha', N.restrict_restrict]
  · rw [f.pullback_restrict, hc', T.restrict_restrict]

variable (hfg : ∀ W a, g.pullback W a = 0 → f.pullback W a = 0)

include hfg in
theorem SamePullback.unique {b : N.functions ⊤} {c c' : T.functions ⊤}
    (h : SamePullback g f b c) (h' : SamePullback g f b c') : c = c' :=
  eq_of_locally_eq fun t _ => by
    obtain ⟨W, a, a', ht, ⟨ha, hc⟩, ha', hc'⟩ := h.map₂ h' t
    refine ⟨Opens.comap f.toContinuousMap W, le_top, ht, ?_⟩
    have := hfg W (a - a') (by rw [map_sub, ha, ha', sub_self])
    rwa [map_sub, hc, hc', sub_eq_zero] at this

include hfg in
theorem exists_samePullback (hg : g.IsEmbedding) (hf : ∀ t, f t ∈ range g) (b : N.functions ⊤) :
    ∃ c, SamePullback g f b c := by
  choose x hx using hf
  choose W _ a hW ha using fun t => hg.exists_pullback_eq b (x t) trivial
  have hW' : ∀ t, f t ∈ W t := fun t => hx t ▸ hW t
  obtain ⟨c, hc, -⟩ := existsUnique_glue (M := T) (U := ⊤)
    (W := fun t => Opens.comap f.toContinuousMap (W t)) (fun t => le_top) (fun t _ => ⟨t, hW' t⟩)
    (fun t => f.pullback (W t) (a t)) fun t t' => by
      have h := hfg (W t ⊓ W t') (M.restrict inf_le_left (a t) - M.restrict inf_le_right (a t'))
        (by rw [map_sub, g.pullback_restrict, g.pullback_restrict, ha, ha, N.restrict_restrict,
          N.restrict_restrict, sub_self])
      rwa [map_sub, f.pullback_restrict, f.pullback_restrict, sub_eq_zero] at h
  exact ⟨c, fun t => ⟨W t, a t, hW' t, ha t, (hc t).symm⟩⟩

include hfg in
theorem exists_hom_samePullback (hg : g.IsEmbedding) (hf : ∀ t, f t ∈ range g) :
    ∃ F : ComplexSuperalgebra.Hom (N.functions ⊤) (T.functions ⊤),
      ∀ b, SamePullback g f b (F b) := by
  choose F hF using exists_samePullback hfg hg hf
  exact ⟨{
    toFun := F
    map_one' := (hF 1).unique hfg fun t => ⟨⊤, 1, trivial, by simp only [map_one], by
      simp only [map_one]⟩
    map_mul' := fun b b' => (hF _).unique hfg fun t => by
      obtain ⟨W, a, a', ht, ⟨ha, hc⟩, ha', hc'⟩ := (hF b).map₂ (hF b') t
      exact ⟨W, a * a', ht, by rw [map_mul, ha, ha', map_mul], by rw [map_mul, hc, hc', map_mul]⟩
    map_zero' := (hF 0).unique hfg fun t => ⟨⊤, 0, trivial, by simp only [map_zero], by
      simp only [map_zero]⟩
    map_add' := fun b b' => (hF _).unique hfg fun t => by
      obtain ⟨W, a, a', ht, ⟨ha, hc⟩, ha', hc'⟩ := (hF b).map₂ (hF b') t
      exact ⟨W, a + a', ht, by rw [map_add, ha, ha', map_add], by rw [map_add, hc, hc', map_add]⟩
    commutes' := fun z => (hF _).unique hfg fun t => ⟨⊤, algebraMap ℂ _ z, trivial, by
      simp only [AlgHom.commutes], by simp only [AlgHom.commutes]⟩
    map_parity := fun b => (hF _).unique hfg fun t => by
      obtain ⟨W, a, ht, ha, hc⟩ := hF b t
      refine ⟨W, (M.functions W).parity a, ht, ?_, ?_⟩
      · rw [(g.pullback W).map_parity, ha, (N.restrict _).map_parity]
      · rw [(f.pullback W).map_parity, hc]
        exact ((T.restrict _).map_parity _).symm }, hF⟩

end

/-- Morphisms into the source of an embedding are determined by their composites. -/
theorem Hom.IsEmbedding.comp_injective {g : Hom N M} (hg : g.IsEmbedding) {h h' : Hom T N}
    (e : g.comp h = g.comp h') : h = h' := by
  have key : ∀ (h : Hom T N) b, SamePullback g (g.comp h) b (h.onGlobal b) := fun h b t => by
    obtain ⟨W, _, a, ht, ha⟩ := hg.exists_pullback_eq b (h t) trivial
    refine ⟨W, a, ht, ha, (congrArg (h.pullback _) ha).trans ?_⟩
    exact (h.pullback_restrict le_top b).trans (T.restrict_restrict _ _ _).symm
  refine Hom.ext_onGlobal fun b => (key h b).unique (fun W a ha => ?_) (e ▸ key h' b)
  exact (congrArg (h.pullback _) ha).trans (map_zero _)

/-- **The morphisms that factor through an embedding**: those with values in its image that pull
back to zero every function which the embedding pulls back to zero. -/
theorem Hom.IsEmbedding.existsUnique_comp_eq {g : Hom N M} (hg : g.IsEmbedding) {f : Hom T M}
    (hf : ∀ t, f t ∈ range g) (hfg : ∀ W a, g.pullback W a = 0 → f.pullback W a = 0) :
    ∃! h, g.comp h = f := by
  obtain ⟨F, hF⟩ := exists_hom_samePullback hfg hg hf
  choose φ hφ using hf
  obtain ⟨h, -, hh⟩ := exists_onGlobal_eq F φ fun b t c hc => by
    obtain ⟨W, a, ht, ha, hc'⟩ := hF b t
    obtain ⟨w, hw⟩ := exists_hasValue ht a
    have hφt : φ t ∈ Opens.comap g.toContinuousMap W := ((hφ t).symm ▸ ht : g (φ t) ∈ W)
    have htW : t ∈ Opens.comap f.toContinuousMap W := ht
    have h₁ := HasValue.pullback g (x := φ t) ((hφ t).symm ▸ hw)
    rw [ha, hasValue_restrict_iff le_top hφt] at h₁
    obtain rfl := h₁.unique (U := ⊤) trivial hc
    have h₂ := hw.pullback f
    rwa [hc', hasValue_restrict_iff le_top htW] at h₂
  have e : g.comp h = f := Hom.ext_onGlobal fun a => by
    rw [Hom.onGlobal_comp, hh]
    exact (hF _).unique hfg fun t => ⟨⊤, a, trivial,
      ((N.restrict_restrict _ _ _).trans (N.restrict_refl _ _)).symm,
      ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)).symm⟩
  exact ⟨h, e, fun h' e' => hg.comp_injective (e'.trans e.symm)⟩

theorem Hom.onOpen_eq_zero_iff (g : Hom T M) {U : Opens M.space}
    (hg : ∀ t, g t ∈ U) {a : M.functions U} : g.onOpen U hg a = 0 ↔ g.pullback U a = 0 := by
  refine ⟨fun h => ?_, fun h => (congrArg (T.restrict _) h).trans (map_zero _)⟩
  exact ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)).symm.trans
    ((congrArg (T.restrict le_top) h).trans (map_zero _))

/-- A function is pulled back to zero if this holds for morphisms through which the given one
factors near each point. -/
theorem Hom.pullback_eq_zero {f : Hom T M} {W : Opens M.space}
    {a : M.functions W} (h : ∀ t, f t ∈ W → ∃ (Q : Opens T.space) (N : CSManifold.{u}) (g : Hom N M)
      (k : Hom (T.sub Q) N), t ∈ Q ∧ g.comp k = f.comp (T.incl Q) ∧ g.pullback W a = 0) :
    f.pullback W a = 0 := eq_of_locally_eq fun t ht => by
  obtain ⟨Q, N, g, k, htQ, e, h0⟩ := h t ht
  refine ⟨Opens.comap f.toContinuousMap W ⊓ Q, inf_le_left, ⟨ht, htQ⟩,
    ((isIsoOnto_incl T Q).bijective_pullback inf_le_right).1 ?_⟩
  have h₁ : (f.comp (T.incl Q)).pullback W a = 0 := by
    rw [Hom.pullback_congr e.symm]
    exact (congrArg _ ((congrArg (k.pullback _) h0).trans (map_zero _))).trans (map_zero _)
  refine ((T.incl Q).pullback_restrict _ _).trans ((congrArg _ h₁).trans ((map_zero _).trans ?_))
  exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm

end FurtherTheory.CSManifold

end
