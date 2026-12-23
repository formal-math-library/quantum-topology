import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenSub

/-!
# Open embeddings of supermanifolds

A morphism `g : N → M` is an isomorphism onto an open subset `U` of `M` when every morphism to `M`
with values in `U` factors through `g` in exactly one way.  The trivialisations of a supermanifold
are such morphisms from superdomains.

## Main definitions

* `FurtherTheory.CSManifold.Hom.IsIsoOnto`: isomorphisms onto open subsets.
* `FurtherTheory.CSManifold.ofDomain t`: the morphism of a trivialisation `t`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {L M N T : CSManifold.{u}}

/-- The morphism `g` is an isomorphism onto the open subset `U`. -/
def Hom.IsIsoOnto (g : Hom N M) (U : Opens M.space) : Prop :=
  (∀ x, g x ∈ U) ∧ ∀ (T : CSManifold.{u}) (f : Hom T M), (∀ t, f t ∈ U) → ∃! h, g.comp h = f

theorem isIsoOnto_incl (M : CSManifold.{u}) (U : Opens M.space) : (M.incl U).IsIsoOnto U :=
  ⟨fun x => x.2, fun _ f h => ⟨f.lift h, incl_comp_lift f h, fun _ hg =>
    incl_comp_injective (hg.trans (incl_comp_lift f h).symm)⟩⟩

/-- An open embedding that is bijective on functions is an isomorphism onto its image. -/
theorem Hom.isIsoOnto_of_bijective {g : Hom N M} (hg : Topology.IsOpenEmbedding g)
    (hb : ∀ V : Opens M.space, (V : Set M.space) ⊆ range g → Function.Bijective (g.pullback V)) :
    g.IsIsoOnto ⟨range g, hg.isOpen_range⟩ := by
  let V : Opens N.space → Opens M.space := fun W => ⟨g '' W, hg.isOpenMap _ W.2⟩
  have hm : ∀ {W W'}, W ≤ W' → V W ≤ V W' := fun h => image_mono h
  have hV : ∀ W, W = Opens.comap g.toContinuousMap (V W) := fun W =>
    Opens.ext (preimage_image_eq _ hg.injective).symm
  let e : ∀ W, M.functions (V W) ≃ₐ[ℂ] N.functions W := fun W =>
    (AlgEquiv.ofBijective (g.pullback (V W)).toAlgHom (hb _ (image_subset_range _ _))).trans
      (N.restrictEquiv (hV W))
  have hp : ∀ {W} b, (e W).symm ((N.functions W).parity b) =
      (M.functions (V W)).parity ((e W).symm b) := fun {W} b => by
    refine (e W).injective (((e W).apply_symm_apply _).trans ?_)
    obtain ⟨a, rfl⟩ := (e W).surjective b
    rw [(e W).symm_apply_apply]
    exact (((N.restrict (hV W).le).comp (g.pullback (V W))).map_parity a).symm
  have he : ∀ {W W'} (h : W ≤ W') b, (e W).symm (N.restrict h b) =
      M.restrict (hm h) ((e W').symm b) := fun {W W'} h b => by
    refine (e W).injective (((e W).apply_symm_apply _).trans ?_)
    obtain ⟨a, rfl⟩ := (e W').surjective b
    rw [(e W').symm_apply_apply]
    exact (N.restrict_restrict _ _ _).trans (g.restrict_pullback (hm h) _ a).symm
  refine ⟨fun x => mem_range_self x, fun T f hf => existsUnique_of_exists_of_unique ?_ ?_⟩
  · choose h hh using hf
    have hc : Continuous h := hg.continuous_iff.2 (by
      rw [show g ∘ h = f from funext hh]
      exact f.toContinuousMap.continuous)
    have hl : ∀ W, Opens.comap ⟨h, hc⟩ W ≤ Opens.comap f.toContinuousMap (V W) := fun W t ht =>
      ⟨h t, ht, hh t⟩
    refine ⟨{
      toContinuousMap := ⟨h, hc⟩
      pullback := fun W =>
        { toAlgHom :=
            ((T.restrict (hl W)).comp (f.pullback (V W))).toAlgHom.comp (e W).symm.toAlgHom
          map_parity := fun b => (congrArg ((T.restrict (hl W)).comp (f.pullback (V W))).toAlgHom
            (hp b)).trans (((T.restrict (hl W)).comp (f.pullback (V W))).map_parity _) }
      pullback_restrict := fun {W W'} hW b => ?_ }, ?_⟩
    · refine (congrArg ((T.restrict (hl W)).comp (f.pullback (V W))).toAlgHom (he hW b)).trans ?_
      exact (f.restrict_pullback (hm hW) _ _).trans (T.restrict_restrict _ _ _).symm
    · refine Hom.ext_onGlobal fun a => ?_
      have ha : (e _).symm (g.pullback ⊤ a) = M.restrict le_top a :=
        (e _).symm_apply_eq.2 (((g.restrict_pullback _ _ a).trans (N.restrict_refl _ _)).symm)
      refine (T.restrict_restrict _ _ _).trans ?_
      refine (congrArg (fun b => T.restrict _ (f.pullback _ b)) ha).trans ?_
      exact f.restrict_pullback _ _ a
  · intro h h' e₁ e₂
    refine Hom.ext_onGlobal fun b => ?_
    obtain ⟨a, rfl⟩ := (e ⊤).surjective b
    have key : ∀ (k k' : Hom T M) (hk : ∀ t, k t ∈ V ⊤) (hk' : ∀ t, k' t ∈ V ⊤), k = k' →
        k.onOpen _ hk a = k'.onOpen _ hk' a := by
      rintro k _ hk hk' rfl
      rfl
    have hg' : ∀ x, g x ∈ V ⊤ := fun x => ⟨x, trivial, rfl⟩
    exact (g.onOpen_comp (V ⊤) hg' h a).symm.trans
      ((key _ _ _ _ (e₁.trans e₂.symm)).trans (g.onOpen_comp (V ⊤) hg' h' a))

theorem Hom.IsIsoOnto.isOpenEmbedding {g : Hom N M} {U : Opens M.space} (h : g.IsIsoOnto U) :
    Topology.IsOpenEmbedding g ∧ range g = U := by
  obtain ⟨k, hk, -⟩ := h.2 _ (M.incl U) fun x => x.2
  have e : k.comp (g.lift h.1) = .id N := (h.2 _ g h.1).unique
    ((congrArg (Hom.comp · (g.lift h.1)) hk).trans (incl_comp_lift g h.1)) rfl
  let σ : N.space ≃ₜ U :=
    { toFun := g.lift h.1
      invFun := k
      left_inv := fun x => congrArg (fun f : Hom N N => f x) e
      right_inv := fun x => Subtype.ext (congrArg (fun f : Hom (M.sub U) M => f x) hk)
      continuous_toFun := (g.lift h.1).toContinuousMap.continuous
      continuous_invFun := k.toContinuousMap.continuous }
  exact ⟨U.isOpenEmbedding'.comp σ.isOpenEmbedding,
    (range_comp Subtype.val σ).trans (by rw [σ.surjective.range_eq, image_univ, Subtype.range_coe])⟩

/-- An isomorphism onto an open subset is bijective on functions. -/
theorem Hom.IsIsoOnto.bijective_pullback {g : Hom N M} {U : Opens M.space} (h : g.IsIsoOnto U)
    {V : Opens M.space} (hV : V ≤ U) : Function.Bijective (g.pullback V) := by
  obtain ⟨k, hk, -⟩ := h.2 _ (M.incl U) fun x => x.2
  have e : k.comp (g.lift h.1) = .id N := (h.2 _ g h.1).unique
    ((congrArg (Hom.comp · (g.lift h.1)) hk).trans (incl_comp_lift g h.1)) rfl
  have hle : V ≤ subImage (Opens.comap (M.incl U).toContinuousMap V) := fun x hx =>
    ⟨⟨x, hV hx⟩, hx, rfl⟩
  constructor
  · intro a b hab
    have key : ∀ f f' : Hom (M.sub U) M, f = f' → f.pullback V a = f.pullback V b →
        f'.pullback V a = f'.pullback V b := by
      rintro _ _ rfl h
      exact h
    have e' := key _ _ hk (congrArg (k.pullback _) hab)
    have := congrArg (M.restrict hle) e'
    refine (M.restrict_refl _ _).symm.trans (Eq.trans ?_ (M.restrict_refl _ _))
    exact ((M.restrict_restrict _ _ _).symm.trans this).trans (M.restrict_restrict _ _ _)
  · intro b
    let W := Opens.comap g.toContinuousMap V
    have hle' : V ≤ subImage (Opens.comap k.toContinuousMap W) := fun x hx =>
      ⟨⟨x, hV hx⟩, by
        have : g (k ⟨x, hV hx⟩) = x := congrArg (fun f : Hom (M.sub U) M => f ⟨x, hV hx⟩) hk
        change g (k ⟨x, hV hx⟩) ∈ V
        rwa [this], rfl⟩
    refine ⟨M.restrict hle' (k.pullback W b), ?_⟩
    have key : ∀ f : Hom N N, f = .id N → ∀ h : W ≤ Opens.comap f.toContinuousMap W,
        N.restrict h (f.pullback W b) = b := by
      rintro _ rfl h
      exact N.restrict_refl _ _
    have hW : W ≤ Opens.comap (k.comp (g.lift h.1)).toContinuousMap W := by
      rw [e]
      exact le_rfl
    refine Eq.trans ?_ (key _ e hW)
    exact (g.pullback_restrict hle' _).trans (N.restrict_restrict _ _ _).symm

/-- An isomorphism of a supermanifold with an open subset carries over trivialisations. -/
theorem Hom.IsIsoOnto.exists_trivialization {g : Hom N M} {U : Opens M.space} (h : g.IsIsoOnto U)
    (x : N.space) : ∃ t : M.Trivialization N.evenDim N.oddDim, g x ∈ t.domain := by
  obtain ⟨t, ht⟩ := N.locallyTrivial x
  have hg := h.isOpenEmbedding
  let e : (⊤ : Opens N.space) → M.space := fun x => g x.1
  have he : Topology.IsOpenEmbedding e := hg.1.comp (Opens.isOpenEmbedding' ⊤)
  have hr : ∀ V : Opens M.space, (V : Set M.space) ⊆ range e → V ≤ U := fun V hV y hy => by
    obtain ⟨x, rfl⟩ := hV hy
    exact h.1 x.1
  have hV : ∀ V : Opens M.space, subImage (Opens.comap ⟨e, he.continuous⟩ V) =
      Opens.comap g.toContinuousMap V := fun V => by
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ⟨⟨y, trivial⟩, hy, rfl⟩⟩
  exact t.exists_of_isOpenEmbedding he
    (fun V hVe => (AlgEquiv.ofBijective (g.pullback V).toAlgHom
      (h.bijective_pullback (hr V hVe))).trans (N.restrictEquiv (hV V)))
    (fun V _ a => ((N.restrict (hV V).le).comp (g.pullback V)).map_parity a)
    (fun V V' hVV _ a => (g.restrict_pullback hVV (hV V).le a).trans
      (N.restrict_restrict _ _ _).symm) ht trivial

end FurtherTheory.CSManifold

namespace FurtherTheory.SuperTrivialization

open CSManifold
open Supermanifold (chartPreimage chartPreimage_mono)

theorem onCoords_restrict {M : CSManifold.{u}} {p q : ℕ} (t : M.Trivialization p q)
    {U U' : Opens M.space} (h : U ≤ U') (a : M.functions U') :
    t.onCoords U (M.restrict h a) = domainRestrict (t.coords_mono h) (t.onCoords U' a) := by
  have e : M.restrict (t.preimage_coords_le U) (M.restrict h a) =
      M.restrict (chartPreimage_mono t.chart (t.coords_mono h))
        (M.restrict (t.preimage_coords_le U') a) := by
    rw [M.restrict_restrict, M.restrict_restrict]
  refine Subtype.ext (funext fun x => ?_)
  refine (congrArg (fun b => (t.triv _ (t.coords_le U) b).1 x) e).trans ?_
  exact t.triv_restrict _ _ (t.coords_mono h) (t.coords_le U') _ x

variable {M : CSManifold.{0}} {p q : ℕ} (t : M.Trivialization p q)

/-- The morphism of a trivialisation from a superdomain. -/
def ofDomain : Hom (superDomain p q t.image) M where
  toContinuousMap := ⟨fun z => (t.chart.symm z).1,
    continuous_subtype_val.comp t.chart.symm.continuous⟩
  pullback V :=
    { toAlgHom := t.onCoords V
      map_parity := fun a => Subtype.ext (funext fun x =>
        (congrArg (fun b => (t.triv _ (t.coords_le V) b).1 x) ((M.restrict _).map_parity a)).trans
          (t.triv_parity _ _ _ x)) }
  pullback_restrict h a := t.onCoords_restrict h a

/-- A trivialisation identifies a superdomain with its domain. -/
theorem isIsoOnto_ofDomain : t.ofDomain.IsIsoOnto t.domain := by
  have hr : range t.ofDomain = t.domain := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ (t.chart.symm z).2, fun hx => ⟨t.chart ⟨x, hx⟩,
      congrArg Subtype.val (t.chart.symm_apply_apply _)⟩⟩
  have he : Topology.IsOpenEmbedding t.ofDomain :=
    t.domain.isOpenEmbedding'.comp t.chart.symm.isOpenEmbedding
  have h := Hom.isIsoOnto_of_bijective he fun V hV => by
    have hV' : V = chartPreimage t.chart (t.coords V) := le_antisymm
      (fun x hx => t.mem_preimage_coords (hr.subset (hV hx)) hx) (t.preimage_coords_le V)
    exact ((M.restrictEquiv hV'.symm).trans (t.triv _ (t.coords_le V))).bijective
  rwa [show (⟨range t.ofDomain, he.isOpen_range⟩ : Opens M.space) = t.domain from Opens.ext hr] at h

end FurtherTheory.SuperTrivialization

end
