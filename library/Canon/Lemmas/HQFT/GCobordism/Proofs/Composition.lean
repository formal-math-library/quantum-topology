/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Gluing
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.GluingExists

/-!
# The gluing of `G`-cobordisms

## Main definitions and results

* `HQFT.GCobordism.IsGluing`: a `G`-cobordism is glued from two others.
* `HQFT.GCobordism.exists_isGluing`: two `G`-cobordisms can be glued.
* `HQFT.GCobordism.IsGluing.isEquivalent`: over an aspherical space the result is unique up to
  equivalence.
-/

open scoped Manifold ContDiff
open Set

universe v w

noncomputable section

namespace HQFT.GCobordism

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {S T U : HomotopyXManifold.{0} X x 2}

/-- The `G`-cobordism `P` is glued from `M` and `N`. -/
def IsGluing (M : GCobordism S T) (N : GCobordism T U) (P : GCobordism S U) : Prop :=
  ∃ (g₀ : M.space.charClass.Rep) (g₁ : N.space.charClass.Rep) (g : P.space.charClass.Rep)
    (f : (M.space.rep g₀).xBase₁.XHomeomorph (N.space.rep g₁).xBase₀)
    (D : XCobordism.Gluing (M.space.rep g₀) (N.space.rep g₁) (P.space.rep g) f),
    (∀ t, f.toDiffeomorph (M.target.toDiffeomorph t) = N.source.toDiffeomorph t) ∧
    (∀ s, D.base₀.toDiffeomorph (M.source.toDiffeomorph s) = P.source.toDiffeomorph s) ∧
    ∀ u, D.base₁.toDiffeomorph (N.target.toDiffeomorph u) = P.target.toDiffeomorph u

section

variable {W₀ W₁ W : XCobordism.{0} X x 2} {a : S.XHomeomorph W₀.xBase₀.toHomotopy}
  {b : T.XHomeomorph W₀.xBase₁.toHomotopy} {b' : T.XHomeomorph W₁.xBase₀.toHomotopy}
  {c : U.XHomeomorph W₁.xBase₁.toHomotopy} {a' : S.XHomeomorph W.xBase₀.toHomotopy}
  {c' : U.XHomeomorph W.xBase₁.toHomotopy} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- A gluing of X-cobordisms with identifications of their ends. -/
theorem isGluing_ofX (D : XCobordism.Gluing W₀ W₁ W f)
    (hb : ∀ t, f.toDiffeomorph (b.toDiffeomorph t) = b'.toDiffeomorph t)
    (ha : ∀ s, D.base₀.toDiffeomorph (a.toDiffeomorph s) = a'.toDiffeomorph s)
    (hc : ∀ u, D.base₁.toDiffeomorph (c.toDiffeomorph u) = c'.toDiffeomorph u) :
    (ofX W₀ a b).IsGluing (ofX W₁ b' c) (ofX W a' c') :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, f, D, hb, ha, hc⟩

end

/-- Every gluing of `G`-cobordisms is one of X-cobordisms. -/
theorem IsGluing.exists_ofX {M : GCobordism S T} {N : GCobordism T U} {P : GCobordism S U}
    (h : M.IsGluing N P) : ∃ (W₀ W₁ W : XCobordism.{0} X x 2) (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
      (D : XCobordism.Gluing W₀ W₁ W f) (a : S.XHomeomorph W₀.xBase₀.toHomotopy)
      (b : T.XHomeomorph W₀.xBase₁.toHomotopy) (b' : T.XHomeomorph W₁.xBase₀.toHomotopy)
      (c : U.XHomeomorph W₁.xBase₁.toHomotopy) (a' : S.XHomeomorph W.xBase₀.toHomotopy)
      (c' : U.XHomeomorph W.xBase₁.toHomotopy), ofX W₀ a b = M ∧ ofX W₁ b' c = N ∧ ofX W a' c' = P ∧
      (∀ t, f.toDiffeomorph (b.toDiffeomorph t) = b'.toDiffeomorph t) ∧
      (∀ s, D.base₀.toDiffeomorph (a.toDiffeomorph s) = a'.toDiffeomorph s) ∧
      ∀ u, D.base₁.toDiffeomorph (c.toDiffeomorph u) = c'.toDiffeomorph u := by
  obtain ⟨g₀, g₁, g, f, D, hb, ha, hc⟩ := h
  exact ⟨_, _, _, f, D, _, _, _, _, _, _, M.ofX_rep g₀, N.ofX_rep g₁, P.ofX_rep g, hb, ha, hc⟩

/-- **Gluings are unique** up to equivalence. -/
theorem IsGluing.isEquivalent (hX : IsEilenbergMacLaneOneB G X) {M M' : GCobordism S T}
    {N N' : GCobordism T U} {P P' : GCobordism S U} (h : M.IsGluing N P) (h' : M'.IsGluing N' P')
    (hM : M.IsEquivalent M') (hN : N.IsEquivalent N') : P.IsEquivalent P' := by
  obtain ⟨W₀, W₁, W, f, D, a₀, b₀, b₁, c₁, a, c, rfl, rfl, rfl, hb, ha, hc⟩ := h.exists_ofX
  obtain ⟨W₀', W₁', W', f', D', a₀', b₀', b₁', c₁', a', c', rfl, rfl, rfl, hb', ha', hc'⟩ :=
    h'.exists_ofX
  obtain ⟨φ₀, o₀, g₀, ea, eb⟩ := isEquivalent_ofX_iff.1 hM
  obtain ⟨φ₁, o₁, g₁, eb', ec⟩ := isEquivalent_ofX_iff.1 hN
  have hm (m) : φ₁ (W₁.incl₀ (f.toDiffeomorph m)) =
      W₁'.incl₀ (f'.toDiffeomorph ((b₀.symm.trans b₀').toDiffeomorph m)) := by
    obtain ⟨t, rfl⟩ := b₀.toDiffeomorph.surjective m
    refine (congrArg (fun m => φ₁ (W₁.incl₀ m)) (hb t)).trans ((eb' t).trans
      (congrArg W₁'.incl₀ ((hb' t).symm.trans ?_)))
    exact congrArg (fun m => f'.toDiffeomorph (b₀'.toDiffeomorph m))
      (b₀.toDiffeomorph.symm_apply_apply t).symm
  obtain ⟨Ψ, o, g, k₀, k₁⟩ := D.exists_diffeomorph hX D' o₀ o₁ (a₀.symm.trans a₀')
    (b₀.symm.trans b₀') (c₁.symm.trans c₁')
    (fun m => (congrArg (fun m => φ₀ (W₀.incl₀ m)) (a₀.toDiffeomorph.apply_symm_apply m)).symm.trans
      (ea _))
    (fun m => (congrArg (fun m => φ₀ (W₀.incl₁ m)) (b₀.toDiffeomorph.apply_symm_apply m)).symm.trans
      (eb _)) hm
    (fun m => (congrArg (fun m => φ₁ (W₁.incl₁ m)) (c₁.toDiffeomorph.apply_symm_apply m)).symm.trans
      (ec _)) g₀ g₁
  refine isEquivalent_ofX_iff.2 ⟨Ψ, o, g, fun s => ?_, fun u => ?_⟩
  · refine (congrArg (fun m => Ψ (W.incl₀ m)) (ha s)).symm.trans ((k₀ _).trans
      (congrArg W'.incl₀ (Eq.trans ?_ (ha' s))))
    exact congrArg (fun m => D'.base₀.toDiffeomorph (a₀'.toDiffeomorph m))
      (a₀.toDiffeomorph.symm_apply_apply s)
  · refine (congrArg (fun m => Ψ (W.incl₁ m)) (hc u)).symm.trans ((k₁ _).trans
      (congrArg W'.incl₁ (Eq.trans ?_ (hc' u))))
    exact congrArg (fun m => D'.base₁.toDiffeomorph (c₁'.toDiffeomorph m))
      (c₁.toDiffeomorph.symm_apply_apply u)

/-- The map of an X-manifold that is identified with a homotopy X-manifold is homotopic to every map
in the class of the latter. -/
theorem _root_.HQFT.HomotopyXManifold.XHomeomorph.homotopicRel_rep {n : ℕ}
    {S : HomotopyXManifold.{0} X x n} {N : XManifold.{0} X x n} (e : S.XHomeomorph N.toHomotopy)
    (g : S.charClass.Rep) : N.charMap.HomotopicRel
      (g.1.1.comp ⟨e.toDiffeomorph.symm, e.toDiffeomorph.symm.continuous⟩) N.basepoints := by
  have h : (N.charMap.comp ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩).HomotopicRel g.1.1
      S.basepoints := Quotient.exact (e.charClass_comp.trans g.2.symm)
  obtain ⟨H⟩ := h.comp_mapsTo (f := ⟨e.toDiffeomorph.symm, e.toDiffeomorph.symm.continuous⟩)
    (mapsTo_iff_image_subset.2 e.symm.image_basepoints.subset)
  exact ⟨H.cast (ContinuousMap.ext fun m =>
    congrArg N.charMap (e.toDiffeomorph.apply_symm_apply m)) rfl⟩

/-- **The ends of a representative can be prescribed.** -/
theorem exists_rep (M : GCobordism S T) (g : S.charClass.Rep) (g' : T.charClass.Rep) :
    ∃ h : M.space.charClass.Rep, (∀ s, h.1.1 (M.space.incl₀ (M.source.toDiffeomorph s)) = g.1.1 s) ∧
      ∀ t, h.1.1 (M.space.incl₁ (M.target.toDiffeomorph t)) = g'.1.1 t := by
  obtain ⟨h, hh⟩ := Quotient.exists_rep M.space.charClass
  obtain ⟨f, H, h₀, h₁⟩ := (M.space.rep ⟨h, hh⟩).exists_homotopicRel_ends
    ((M.sourceAt ⟨h, hh⟩).homotopicRel_rep g) ((M.targetAt ⟨h, hh⟩).homotopicRel_rep g')
  refine ⟨⟨⟨f, fun p hp => (H.fst_eq_snd hp).symm.trans (h.2 p hp)⟩,
    (Quotient.sound H.symm).trans hh⟩, fun s => (h₀ _).trans ?_, fun t => (h₁ _).trans ?_⟩
  · exact congrArg g.1.1 (M.source.toDiffeomorph.symm_apply_apply s)
  · exact congrArg g'.1.1 (M.target.toDiffeomorph.symm_apply_apply t)

/-- Representatives with the same map on the surface between them fit together. -/
theorem exists_seam (M : GCobordism S T) (N : GCobordism T U) {h : M.space.charClass.Rep}
    {k : N.space.charClass.Rep} {g : T.charClass.Rep}
    (hg : ∀ t, h.1.1 (M.space.incl₁ (M.target.toDiffeomorph t)) = g.1.1 t)
    (kg : ∀ t, k.1.1 (N.space.incl₀ (N.source.toDiffeomorph t)) = g.1.1 t) :
    ∃ f : (M.space.rep h).xBase₁.XHomeomorph (N.space.rep k).xBase₀,
      ∀ t, f.toDiffeomorph (M.target.toDiffeomorph t) = N.source.toDiffeomorph t := by
  let e := M.target.symm.trans N.source
  have he (t) : e.toDiffeomorph (M.target.toDiffeomorph t) = N.source.toDiffeomorph t :=
    congrArg N.source.toDiffeomorph (M.target.toDiffeomorph.symm_apply_apply t)
  refine ⟨⟨e.toDiffeomorph, e.isPreserving, e.image_basepoints, fun m => ?_⟩, he⟩
  obtain ⟨t, rfl⟩ := M.target.toDiffeomorph.surjective m
  exact (congrArg (fun m => k.1.1 (N.space.incl₀ m)) (he t)).trans ((kg t).trans (hg t).symm)

/-- **Gluings exist.** -/
theorem exists_isGluing (M : GCobordism S T) (N : GCobordism T U) : ∃ P, M.IsGluing N P := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep S.charClass
  obtain ⟨g', hg'⟩ := Quotient.exists_rep T.charClass
  obtain ⟨g'', hg''⟩ := Quotient.exists_rep U.charClass
  obtain ⟨h, -, hh⟩ := M.exists_rep ⟨g, hg⟩ ⟨g', hg'⟩
  obtain ⟨k, hk, -⟩ := N.exists_rep ⟨g', hg'⟩ ⟨g'', hg''⟩
  obtain ⟨f, hf⟩ := M.exists_seam N hh hk
  obtain ⟨W, ⟨D⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing _ _ f
  exact ⟨ofX W ((M.sourceAt h).trans D.base₀.toHomotopy) ((N.targetAt k).trans D.base₁.toHomotopy),
    h, k, ⟨_, rfl⟩, f, D, hf, fun _ => rfl, fun _ => rfl⟩

end HQFT.GCobordism

end
