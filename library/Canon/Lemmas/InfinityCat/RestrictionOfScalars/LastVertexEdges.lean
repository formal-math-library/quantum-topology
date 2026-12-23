import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Sections with a Cartesian transformation to a module

Let `g` and `y` be sections of a left-tensored infinity-category and let a transformation from
`g` to `y` over the base have, over every `[n]`, an invertible component at the marked entry.
If the image of `g` is an algebra and `y` is a module, then `g` is a module: its edges over the
inclusions of intervals keeping the last vertex are coCartesian (compare Lurie, *Higher algebra*,
Lemma 4.2.3.2 and its proof).

## Main results

* `InfinityCat.isCoCartesianEdge_of_two_squares`: squares with invertible sides at the targets
  carry coCartesian edges to one another.
* `InfinityCat.IsLeftTensored.isInvertibleEdge_of_map_of_square`: invertibility is detected by
  the family and the marked entry.
* `InfinityCat.IsLeftTensored.isLeftModule_of_transformation`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

section Nerve

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- An edge over an identity lies over a degenerate edge. -/
theorem app_edge_eq_σ_of_arrowBelow {a b : X _⦋0⦌} (e : Edge a b) (hb : p.app _ b = p.app _ a)
    (h : arrowBelow p e = eqToHom (congrArg nerveEquiv hb.symm)) :
    p.app _ e.edge = (nerve D).σ 0 (p.app _ a) := by
  have key : ∀ {u v : (nerve D) _⦋0⦌} (f : Edge u v) (hv : v = u),
      nerve.homEquiv f = eqToHom (congrArg nerveEquiv hv.symm) → f.edge = (nerve D).σ 0 u := by
    intro u v f hv hf
    subst hv
    rw [show f = Edge.id v from nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id v).symm),
      Edge.id_edge]
  exact key (e.map p) hb h

/-- In two squares with coCartesian sides over one arrow and invertible sides at the targets, the
fourth such side is coCartesian. -/
theorem isCoCartesianEdge_of_two_squares [InnerFibration p] [Quasicategory X]
    {a a' b b' x x' : X _⦋0⦌} {c : Edge a b} {c' : Edge a' b'} {d : Edge a x} {d' : Edge a' x'}
    {l : Edge a a'} {s : Edge b b'} {t : Edge x x'} {f : (nerve D) _⦋1⦌} {v : (nerve D) _⦋0⦌}
    (hc : IsCoCartesianEdge p c.edge) (hc' : IsCoCartesianEdge p c'.edge)
    (hd' : IsCoCartesianEdge p d'.edge) (pc : p.app _ c.edge = f) (pc' : p.app _ c'.edge = f)
    (pd : p.app _ d.edge = f) (pd' : p.app _ d'.edge = f)
    (hs : p.app _ s.edge = (nerve D).σ 0 v) (ht : p.app _ t.edge = (nerve D).σ 0 v)
    (hsq : HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk s.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated)
    (hsq' : HomotopyCategory.homMk d.toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk d'.toTruncated)
    (hsi : IsIso (HomotopyCategory.homMk s.toTruncated))
    (hti : IsIso (HomotopyCategory.homMk t.toTruncated)) :
    IsCoCartesianEdge p d.edge := by
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (c.map p) (d.map p) (pc.trans pd.symm)
  obtain ⟨k, hk, ⟨tk⟩⟩ := hc.exists_comp_eq d _ hφ
  obtain ⟨hb', k', hk', hck', hk'i⟩ := hc'.exists_comparison hd' (pc'.trans pd'.symm)
  have hck := (TwoCells.nonempty_compStruct_iff c k d).1 ⟨tk⟩
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk k.toTruncated ≫ HomotopyCategory.homMk t.toTruncated)
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk s.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated)
  obtain ⟨tg⟩ := (TwoCells.nonempty_compStruct_iff k t g).2 hg.symm
  obtain ⟨tg'⟩ := (TwoCells.nonempty_compStruct_iff s k' g').2 hg'.symm
  obtain ⟨hs', hbs⟩ := arrowBelow_eq_eqToHom hs
  obtain ⟨ht', hbt⟩ := arrowBelow_eq_eqToHom ht
  have key : HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk g'.toTruncated := by
    refine hc.eq_of_comp_eq ?_ ?_
    · rw [← arrowBelow_comp tg, ← arrowBelow_comp tg', hbs, hbt, hk, hk', eqToHom_trans,
        eqToHom_trans]
    · rw [hg, hg', reassoc_of% hck, hsq', reassoc_of% hsq, hck']
  rw [hg, hg'] at key
  have hkt : IsIso (HomotopyCategory.homMk k.toTruncated ≫
      HomotopyCategory.homMk t.toTruncated) := by rw [key]; infer_instance
  have hki := IsIso.of_isIso_comp_right (HomotopyCategory.homMk k.toTruncated)
    (HomotopyCategory.homMk t.toTruncated)
  have hkc : IsCoCartesianEdge p k.edge := isCoCartesianEdge_of_isInvertibleEdge
    (inferInstance : InnerFibration p) k ((SSet.isInvertibleEdge_iff_isIso_homMk k).2 hki)
  exact tk.d₁ ▸ IsCoCartesianEdge.long_of_triangle (inferInstance : InnerFibration p) tk.simplex
    (tk.d₂.symm ▸ hc) (tk.d₀.symm ▸ hkc)

/-- An edge that factors one coCartesian edge through another over one arrow is invertible. -/
theorem IsCoCartesianEdge.isInvertibleEdge_of_comp [Quasicategory X] {a b b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a b'} {k : Edge b b'} (he : IsCoCartesianEdge p e.edge)
    (he' : IsCoCartesianEdge p e'.edge) {v : (nerve D) _⦋0⦌}
    (hk : p.app _ k.edge = (nerve D).σ 0 v)
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk k.toTruncated =
      HomotopyCategory.homMk e'.toTruncated) :
    X.IsInvertibleEdge k.edge := by
  obtain ⟨hb, hbk⟩ := arrowBelow_eq_eqToHom hk
  refine he.isInvertibleEdge_of_square he' (l := Edge.id a) rfl hb ?_ hbk ?_
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id a))
  · rw [arrowBelow_id]; rfl
  · exact h.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm))

end Nerve

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- In a left-tensored infinity-category an edge over `[n]` is invertible if its image in `A` is
and it completes a square of coCartesian edges to the marked entries with an invertible edge. -/
theorem IsLeftTensored.isInvertibleEdge_of_map_of_square (hE : IsLeftTensored p r) {n : ℕ}
    {a a' b b' : M _⦋0⦌} {l : Edge a a'} {e : Edge a b} {e' : Edge a' b'} {t : Edge b b'}
    (hl : (r ≫ p).app _ l.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋n⦌))
    (hlr : A.IsInvertibleEdge (r.app _ l.edge))
    (he : IsCoCartesianEdge (r ≫ p) e.edge) (he' : IsCoCartesianEdge (r ≫ p) e'.edge)
    (hpe : (r ≫ p).app _ e.edge = (NDelta.lastVertexEdge n).edge)
    (hpe' : (r ≫ p).app _ e'.edge = (NDelta.lastVertexEdge n).edge)
    (hpt : (r ≫ p).app _ t.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    (hsq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
    (ht : M.IsInvertibleEdge t.edge) : M.IsInvertibleEdge l.edge := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := hE.isIsofibration.2.1
  let v : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
  obtain ⟨F, hF, heq⟩ := hE.segal n
  let l₁ : (fibre (r ≫ p) v : SSet.{u}) _⦋1⦌ :=
    ⟨l.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hl⟩
  let x : (fibre (r ≫ p) v : SSet.{u}) _⦋0⦌ :=
    ⟨a, by rw [vertex_mem_fibre_iff, ← l.src_eq, δ_naturality_apply, hl]
           exact δ_comp_σ_succ_apply (0 : Fin 1) _⟩
  let y : (fibre (r ≫ p) v : SSet.{u}) _⦋0⦌ :=
    ⟨a', by rw [vertex_mem_fibre_iff, ← l.tgt_eq, δ_naturality_apply, hl]
            exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _⟩
  let ε : Edge x y := Edge.mk l₁ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  have hεF : IsInvertibleEdge (ε.map F) :=
    IsAssociatedFunctor.isInvertibleEdge_map (p := π) hF ε (l := l) (r := t)
      he he' hpe hpe' rfl hpt hsq ht
  obtain ⟨f, hf, hfi⟩ := exists_invertible_fibre_edge (q := p) (s := v)
    ((isInvertibleEdge_iff_edge (l.map r)).2 hlr)
    (by rw [Edge.map_edge, ← NatTrans.comp_app_apply]; exact hl)
  have hεr : IsInvertibleEdge (ε.map (fibreMap (p := r ≫ p) (q := p) r rfl v)) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' f) (Subtype.ext hf) hfi
  have hpair : IsInvertibleEdge (ε.map (lift (fibreMap (p := r ≫ p) (q := p) r rfl v) F)) :=
    IsInvertibleEdge.of_prod
      (isInvertibleEdge_of_edge_eq (f := ε.map (fibreMap (p := r ≫ p) (q := p) r rfl v)) rfl hεr)
      (isInvertibleEdge_of_edge_eq (f := ε.map F) rfl hεF)
  have := heq.1
  exact LocalizationExistence.isInvertibleEdge_app (fibre (r ≫ p) v).ι
    ((isInvertibleEdge_iff_edge ε).1 (heq.isInvertibleEdge_of_map ε hpair))

/-- The inclusion of the last vertex is a last vertex inclusion. -/
theorem isLastVertexEdge_lastVertexEdge (n : ℕ) :
    NDelta.IsLastVertexEdge (NDelta.lastVertexEdge.{u} n).edge := by
  refine ⟨fun k i => ?_, rfl⟩
  fin_cases i
  rfl

/-- The inclusion of the last vertex of `[0]` gives a degenerate edge. -/
theorem lastVertexEdge_zero_edge :
    (NDelta.lastVertexEdge.{u} 0).edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := Subsingleton.elim _ _
  rw [NDelta.lastVertexEdge, h]
  exact congrArg Edge.edge (nerve.edgeMk_id (C := (DeltaN.{u} 1)ᵒᵖ) (op (DeltaN.of fun _ => ⦋0⦌)))

/-- A section with an algebra as image and a transformation to a module whose components have
invertible marked entries is a module. -/
theorem IsLeftTensored.isLeftModule_of_transformation (hE : IsLeftTensored p r)
    {g y : NDelta.{u} 1 ⟶ M} (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ M) (h₀ : ι₀ ≫ H = g) (h₁ : ι₁ ≫ H = y)
    (hH : H ≫ r ≫ p = fst _ _) (hg : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (g ≫ r))
    (hy : IsLeftModule p r y)
    (F : ∀ n : ℕ, (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (hF : ∀ n, IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) (F n))
    (hz : ∀ n (hm : (component H h₀ h₁ (NDelta.pt fun _ => ⦋n⦌)).edge ∈
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌)),
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((F n).app _ ⟨(component H h₀ h₁ (NDelta.pt fun _ => ⦋n⦌)).edge, hm⟩)) :
    IsLeftModule p r g := by
  refine ⟨hg, ?_⟩
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have := hE.isIsofibration.1
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := hE.isIsofibration.2.1
  let z : ∀ v, Edge (g.app _ v) (y.app _ v) := component H h₀ h₁
  have hzπ : ∀ v, π.app _ (z v).edge = (NDelta 1).σ 0 v := fun v => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    change SSet.yonedaEquiv ((lift (SSet.const v) (𝟙 Δ[1]) ≫ H) ≫ r ≫ p) = _
    rw [Category.assoc, hH, lift_fst]
    exact SSet.yonedaEquiv_const_one v
  have hgπ : ∀ {v w : (NDelta.{u} 1) _⦋0⦌} (e : Edge v w), π.app _ (e.map g).edge = e.edge := by
    intro v w e
    have h : g ≫ r ≫ p = 𝟙 (NDelta.{u} 1) := by rw [← h₀, Category.assoc, hH, ι₀_fst]
    exact congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta 1 => φ.app _ e.edge) h
  have hyπ : ∀ {v w : (NDelta.{u} 1) _⦋0⦌} (e : Edge v w), π.app _ (e.map y).edge = e.edge := by
    intro v w e
    have h : y ≫ r ≫ p = 𝟙 (NDelta.{u} 1) := by rw [← h₁, Category.assoc, hH, ι₁_fst]
    exact congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta 1 => φ.app _ e.edge) h
  -- the images at the marked entries
  have hFz : ∀ n, ∃ (b b' : M _⦋0⦌) (c : Edge (g.app _ (NDelta.pt fun _ => ⦋n⦌)) b)
      (c' : Edge (y.app _ (NDelta.pt fun _ => ⦋n⦌)) b') (s : Edge b b'),
      IsCoCartesianEdge π c.edge ∧ IsCoCartesianEdge π c'.edge ∧
      π.app _ c.edge = (NDelta.lastVertexEdge n).edge ∧
      π.app _ c'.edge = (NDelta.lastVertexEdge n).edge ∧
      π.app _ s.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) ∧
      IsIso (HomotopyCategory.homMk s.toTruncated) ∧
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk s.toTruncated =
        HomotopyCategory.homMk (z (NDelta.pt fun _ => ⦋n⦌)).toTruncated ≫
          HomotopyCategory.homMk c'.toTruncated := by
    intro n
    let v : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
    obtain ⟨K, ⟨hK, hKc⟩, K₀, K₁⟩ := hF n
    have hm : (z v).edge ∈ (fibre (r ≫ p) v).obj (op ⦋1⦌) :=
      mem_fibre_of_app_eq (SimplexCategory.σ 0) (hzπ v)
    let ε : Edge (X := (fibre (r ≫ p) v : SSet.{u}))
        ⟨g.app _ v, by
          rw [vertex_mem_fibre_iff, ← (z v).src_eq, δ_naturality_apply]
          exact (congrArg ((NDelta 1).δ 1) (hzπ v)).trans (δ_comp_σ_succ_apply (0 : Fin 1) _)⟩
        ⟨y.app _ v, by
          rw [vertex_mem_fibre_iff, ← (z v).tgt_eq, δ_naturality_apply]
          exact (congrArg ((NDelta 1).δ 0) (hzπ v)).trans
            (δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _)⟩ :=
      Edge.mk ⟨(z v).edge, hm⟩ (Subtype.ext (z v).src_eq) (Subtype.ext (z v).tgt_eq)
    have hov : ∀ w, π.app _ (component K K₀ K₁ w).edge = (NDelta.lastVertexEdge n).edge :=
      fun w => (SSet.yonedaEquiv_comp _ _).symm.trans
        (by rw [Category.assoc]; exact (congrArg (fun φ => SSet.yonedaEquiv (_ ≫ φ)) hK).trans
              (component_snd_yonedaEquiv_symm _ w))
    let xg : (fibre (r ≫ p) v : SSet.{u}) _⦋0⦌ := (fibre (r ≫ p) v : SSet.{u}).δ 1 ε.edge
    let xy : (fibre (r ≫ p) v : SSet.{u}) _⦋0⦌ := (fibre (r ≫ p) v : SSet.{u}).δ 0 ε.edge
    let c : Edge (g.app _ v) ((tensoredUnderlying p r).ι.app _ ((F n).app _ xg)) :=
      Edge.mk (component K K₀ K₁ xg).edge
        ((component K K₀ K₁ xg).src_eq.trans (z v).src_eq) (component K K₀ K₁ xg).tgt_eq
    let c' : Edge (y.app _ v) ((tensoredUnderlying p r).ι.app _ ((F n).app _ xy)) :=
      Edge.mk (component K K₀ K₁ xy).edge
        ((component K K₀ K₁ xy).src_eq.trans (z v).tgt_eq) (component K K₀ K₁ xy).tgt_eq
    let s : Edge ((tensoredUnderlying p r).ι.app _ ((F n).app _ xg))
        ((tensoredUnderlying p r).ι.app _ ((F n).app _ xy)) :=
      ((Edge.mk' ε.edge).map (F n)).map (tensoredUnderlying p r).ι
    refine ⟨_, _, c, c', s, hKc xg, hKc xy, hov xg, hov xy, ?_, ?_,
      homMk_square_congr (e := component K K₀ K₁ xg) (e' := component K K₀ K₁ xy)
        (r := (Edge.mk' ε.edge).map (F n ≫ (tensoredUnderlying p r).ι))
        (l := (Edge.mk' ε.edge).map (fibre (r ≫ p) v).ι) rfl
        (NatTrans.comp_app_apply (F n) _ _ ε.edge) rfl rfl
        (homMk_component_square K K₀ K₁ (Edge.mk' ε.edge))⟩
    · rw [Edge.map_edge]
      exact (congrArg (fun φ : (tensoredUnderlying p r : SSet.{u}) ⟶ NDelta 1 =>
        φ.app _ (ε.map (F n)).edge) (fibre_ι_comp (r ≫ p) _)).trans (const_app_one _ _)
    · exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        (LocalizationExistence.isInvertibleEdge_app (tensoredUnderlying p r).ι (hz n hm))
  -- the component at `[0]` is invertible
  have hz₀ : IsIso (HomotopyCategory.homMk (z (NDelta.pt fun _ => ⦋0⦌)).toTruncated) := by
    obtain ⟨b, b', c, c', s, hc, hc', pc, pc', -, hs, hsq⟩ := hFz 0
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate hc (pc.trans lastVertexEdge_zero_edge)
    obtain ⟨I'⟩ :=
      IsCoCartesianEdge.invStruct_of_degenerate hc' (pc'.trans lastVertexEdge_zero_edge)
    have := (SSet.isInvertibleEdge_iff_isIso_homMk c).1 ⟨I⟩
    have := (SSet.isInvertibleEdge_iff_isIso_homMk c').1 ⟨I'⟩
    have : IsIso (HomotopyCategory.homMk (z (NDelta.pt fun _ => ⦋0⦌)).toTruncated ≫
        HomotopyCategory.homMk c'.toTruncated) := by
      rw [← hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (HomotopyCategory.homMk c'.toTruncated)
  -- the inclusions of last vertices
  have hlast : ∀ n, IsCoCartesianEdge π ((NDelta.lastVertexEdge n).map g).edge := fun n => by
    obtain ⟨b, b', c, c', s, hc, hc', pc, pc', ps, hs, hsq⟩ := hFz n
    exact isCoCartesianEdge_of_two_squares hc hc'
      (d' := (NDelta.lastVertexEdge n).map y) (t := z (NDelta.pt fun _ => ⦋0⦌))
      (hy.isCoCartesianEdge _ (isLastVertexEdge_lastVertexEdge n)) pc pc' (hgπ _) (hyπ _) ps
      (hzπ _) hsq (homMk_component_square H h₀ h₁ (NDelta.lastVertexEdge n)).symm hs hz₀
  -- an inclusion keeping the last vertex
  intro e he
  obtain ⟨n, hn⟩ := NDelta.exists_pt_eq ((NDelta.{u} 1).δ 1 e)
  obtain ⟨m, hm⟩ := NDelta.exists_pt_eq ((NDelta.{u} 1).δ 0 e)
  let e' : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ => ⦋m⦌) :=
    Edge.mk e hn.symm hm.symm
  change IsCoCartesianEdge π (e'.map g).edge
  obtain ⟨T⟩ : Nonempty (Edge.CompStruct e' (NDelta.lastVertexEdge m)
      (NDelta.lastVertexEdge n)) := by
    obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (C := (DeltaN.{u} 1)ᵒᵖ) e'
    have hlast' : ((φ.unop 0).toOrderHom (Fin.last _)) = Fin.last _ := by
      have h := he.2
      rw [show e = ComposableArrows.mk₁ φ from congrArg Edge.edge hφ.symm] at h
      exact h
    rw [← hφ]
    refine (nerve.nonempty_compStruct_iff _ _ _).2 (Quiver.Hom.unop_inj (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
    exact hlast'
  have hq := hE.isCoCartesianFibration
  obtain ⟨c₀, hc₀s, hc₀p, hc₀⟩ := hq.2 (g.app _ (NDelta.pt fun _ => ⦋n⦌)) e
    (e'.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1
      ((vertex_mem_fibre_iff (r ≫ p) _ _).2 (by
        rw [← (z _).src_eq, δ_naturality_apply]
        exact (congrArg ((NDelta 1).δ 1) (hzπ _)).trans
          (δ_comp_σ_succ_apply (0 : Fin 1) _)))).symm)
  let c : Edge (g.app _ (NDelta.pt fun _ => ⦋n⦌)) (M.δ 0 c₀) := Edge.mk c₀ hc₀s rfl
  have hc : IsCoCartesianEdge π c.edge := hc₀
  obtain ⟨hy', hφ'⟩ := homEquiv_comp_eqToHom (c.map π) ((e'.map g).map π)
    (hc₀p.trans (hgπ e').symm)
  obtain ⟨q, hq', ⟨tq⟩⟩ := hc.exists_comp_eq (e'.map g) _ hφ'
  have hqπ : π.app _ q.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋m⦌) := by
    refine (app_edge_eq_σ_of_arrowBelow q hy'.symm hq').trans (congrArg _ ?_)
    refine hy'.trans ?_
    rw [← ((e'.map g).map π).tgt_eq]
    exact (congrArg ((NDelta 1).δ 0) (hgπ e')).trans e'.tgt_eq
  -- its family component
  have hqr : A.IsInvertibleEdge (r.app _ q.edge) := by
    let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
    refine IsCoCartesianEdge.isInvertibleEdge_of_comp (p := p') (e := c.map r)
      (e' := (e'.map g).map r) (k := q.map r) (hE.isCoCartesianEdge_map _ hc₀)
      (hg.2 e (isCoCartesianEdge_of_isIso _ e) he.1) hqπ ?_
    exact HomotopyCategory.homMk_comp_homMk (tq.map r).toTruncated
  -- its marked component
  obtain ⟨c₂', hc₂s, hc₂p, hc₂⟩ := hq.2 (M.δ 0 c₀) (NDelta.lastVertexEdge m).edge (by
    rw [(NDelta.lastVertexEdge m).src_eq, δ_naturality_apply]
    exact (e'.tgt_eq.symm.trans (congrArg ((NDelta 1).δ 0) hc₀p.symm)))
  let c₂ : Edge (M.δ 0 c₀) (M.δ 0 c₂') := Edge.mk c₂' hc₂s rfl
  -- the composite through the last vertex of `[m]`
  obtain ⟨u₂, hu₂⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk q.toTruncated ≫
    HomotopyCategory.homMk ((NDelta.lastVertexEdge m).map g).toTruncated)
  obtain ⟨tu₂⟩ := (TwoCells.nonempty_compStruct_iff q _ u₂).2 hu₂.symm
  have hu₂π : π.app _ u₂.edge = (NDelta.lastVertexEdge m).edge := by
    have h := nerve_ext_two (x := π.app _ tu₂.simplex)
      (y := (NDelta.{u} 1).σ 0 (NDelta.lastVertexEdge m).edge) ?_ ?_
    · rw [← tu₂.d₁, δ_naturality_apply, h]
      exact δ_comp_σ_succ_apply (0 : Fin 2) _
    · rw [← δ_naturality_apply, tu₂.d₂, hqπ]
      exact ((δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
        (congrArg ((NDelta 1).σ 0) (NDelta.lastVertexEdge m).src_eq)).symm
    · rw [← δ_naturality_apply, tu₂.d₀, hgπ]
      exact (δ_comp_σ_self_apply (0 : Fin 2) _).symm
  obtain ⟨hy₃, hφ₃⟩ := homEquiv_comp_eqToHom (c₂.map π) (u₂.map π) (hc₂p.trans hu₂π.symm)
  obtain ⟨t, ht', ⟨tt⟩⟩ := hc₂.exists_comp_eq (p := π) (e := c₂) u₂ _ hφ₃
  have htπ : π.app _ t.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) := by
    refine (app_edge_eq_σ_of_arrowBelow t hy₃.symm ht').trans (congrArg _ ?_)
    refine hy₃.trans ?_
    rw [← (u₂.map π).tgt_eq, Edge.map_edge, hu₂π]
    exact (NDelta.lastVertexEdge m).tgt_eq
  obtain ⟨c₃, hc₃⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk c.toTruncated ≫
    HomotopyCategory.homMk c₂.toTruncated)
  obtain ⟨tc₃⟩ := (TwoCells.nonempty_compStruct_iff c c₂ c₃).2 hc₃.symm
  have hc₃c : IsCoCartesianEdge π c₃.edge := tc₃.d₁ ▸
    IsCoCartesianEdge.long_of_triangle (inferInstance : InnerFibration π) tc₃.simplex
      (tc₃.d₂.symm ▸ hc) (tc₃.d₀.symm ▸ hc₂)
  have hsq : HomotopyCategory.homMk c₂.toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
      HomotopyCategory.homMk q.toTruncated ≫
        HomotopyCategory.homMk ((NDelta.lastVertexEdge m).map g).toTruncated :=
    (HomotopyCategory.homMk_comp_homMk tt.toTruncated).trans hu₂
  have hti : M.IsInvertibleEdge t.edge := by
    refine IsCoCartesianEdge.isInvertibleEdge_of_comp hc₃c (hlast n) htπ ?_
    rw [hc₃, Category.assoc, hsq, reassoc_of%
      (HomotopyCategory.homMk_comp_homMk tq.toTruncated)]
    exact HomotopyCategory.homMk_comp_homMk (T.map g).toTruncated
  have hqi : M.IsInvertibleEdge q.edge :=
    hE.isInvertibleEdge_of_map_of_square (e := c₂) hqπ hqr hc₂ (hlast m) hc₂p (hgπ _) htπ hsq hti
  exact tq.d₁ ▸ IsCoCartesianEdge.long_of_triangle (inferInstance : InnerFibration π) tq.simplex
    (tq.d₂.symm ▸ hc) (tq.d₀.symm ▸
      isCoCartesianEdge_of_isInvertibleEdge (inferInstance : InnerFibration π) q hqi)

end InfinityCat
