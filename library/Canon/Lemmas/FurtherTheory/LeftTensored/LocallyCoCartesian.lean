import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.Composition
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Invariance
import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Left-tensored infinity-categories as locally coCartesian fibrations

Let `r : M ⟶ A` exhibit an infinity-category as left tensored over the monoidal infinity-category
`p : A ⟶ N(Δᵒᵖ)`.  Over `[n]` the map `r` is a projection from a product up to equivalence, so
every morphism of `A` has locally coCartesian lifts.  A morphism of `M` is locally coCartesian
exactly when it becomes coCartesian over `N(Δᵒᵖ)` after the projection of its end to the marked
entry.

See more: Lurie, *Higher algebra*, Lemma 4.2.2.20 and Remark 4.2.2.21.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace FurtherTheory.LeftTensored

/-- An isofibration that is an equivalence followed by a coCartesian fibration is a coCartesian
fibration. -/
theorem isCoCartesianFibration_of_isEquivalence {X P S : SSet.{u}} {E : X ⟶ P} {q : P ⟶ S}
    {π : X ⟶ S} (hE : IsEquivalence E) (hq : IsCoCartesianFibration q) (h : E ≫ q = π)
    (hπ : InfinityCat.IsIsofibration π) : IsCoCartesianFibration π := by
  subst h
  obtain ⟨hX, hP, -⟩ := id hE
  have hS := hπ.2.1
  have := isEquivalence_hoFunctor_map hE
  refine FoundationalLemmas.isCoCartesianFibration_of_upToEquivalence hπ ⟨hX, hS, fun x d f => ?_⟩
  -- a coCartesian lift `e` in `P` and an object `x'` of `X` over its end
  obtain ⟨e, he, hqe, hc⟩ := hq.2 (E.app _ x) f.edge f.src_eq
  obtain rfl : d = q.app _ (P.δ 0 e) := by rw [δ_naturality_apply, hqe, f.tgt_eq]
  obtain ⟨⟨⟨x'⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage (F := (hoFunctor.map E).toFunctor)
    (Truncated.HomotopyCategory.mk (P.δ 0 e))
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (E := P) (x := E.app _ x') (y := P.δ 0 e) m.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk k (hk ▸ m.isIso_hom)
  let ε : SSet.Edge (E.app _ x) (P.δ 0 e) := Edge.mk e he rfl
  obtain ⟨g, hg⟩ := (hoFunctor.map E).toFunctor.map_surjective
    (homMk (V := (truncation 2).obj P) ε.toTruncated ≫ homMk I.inv.toTruncated :
      (hoFunctor.map E).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
        (hoFunctor.map E).toFunctor.obj (Truncated.HomotopyCategory.mk x'))
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq (E := X) g
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct ε I.inv (f'.map E)) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hg.symm
  have hinv := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.invHomId⟩
  obtain ⟨t'⟩ : Nonempty (Edge.CompStruct (f'.map E) k ε) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 <|
      (congrArg (· ≫ homMk k.toTruncated) hg).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (homMk ε.toTruncated ≫ ·)
          (hinv.trans (Truncated.HomotopyCategory.homMk_id _))).trans (Category.comp_id _)
  refine ⟨x', f', k.map q, ⟨P, E, q, hE, rfl, hq.1, (congrArg (IsCoCartesianEdge q) t.d₁).mp ?_⟩,
    ⟨I.inv.map q, I.inv.map q, ⟨(I.map q).homInvId⟩, ⟨(I.map q).invHomId⟩⟩,
    ⟨(t'.map q).ofEq rfl rfl hqe⟩⟩
  exact IsCoCartesianEdge.long_of_triangle hq.1 t.simplex (t.d₂.symm ▸ hc) (t.d₀.symm ▸
    isCoCartesianEdge_of_isInvertibleEdge hq.1 I.inv
      ⟨(⟨k, I.invHomId, I.homInvId⟩ : I.inv.InvStruct).ofEq rfl⟩)

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- On the fibres over `[n]` the map to the algebra is a coCartesian fibration. -/
theorem isCoCartesianFibration_fibreMap (h : IsLeftTensored p r) (n : ℕ) :
    IsCoCartesianFibration (fibreMap (p := r ≫ p) (q := p) r rfl
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) := by
  obtain ⟨F, -, hE⟩ := h.segal n
  have hp := h.isDeltaMonoidal.isCoCartesianFibration.1
  have hM := h.isCoCartesianFibration.1
  have hU : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  exact isCoCartesianFibration_of_isEquivalence hE
    (isCoCartesianFibration_fst_of_quasicategory _ _) (lift_fst _ _)
    (h.isIsofibration.of_isPullback (isPullback_fibreMap_ι r rfl _))

/-- The vertices of `N(Δᵒᵖ)` are the intervals. -/
theorem exists_eq_pt (s : (NDelta.{u} 1) _⦋0⦌) : ∃ n : ℕ, s = NDelta.pt fun _ => ⦋n⦌ := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨⟨d⟩⟩ := X
  refine ⟨(d 0).len,
    congrArg (fun c => nerveEquiv.symm (op (DeltaN.of.{u} c))) (funext fun k => ?_)⟩
  obtain rfl := Subsingleton.elim k 0
  rfl

/-- Every edge of the algebra in a fibre over `N(Δᵒᵖ)` has a locally coCartesian lift. -/
theorem exists_isLocallyCoCartesianEdge_fibre (h : IsLeftTensored p r) (x : M _⦋0⦌) (ψ : A _⦋1⦌)
    (s : (NDelta.{u} 1) _⦋0⦌) (hψ : p.app _ ψ = (NDelta.{u} 1).σ 0 s) (hx : A.δ 1 ψ = r.app _ x) :
    ∃ e : M _⦋1⦌, M.δ 1 e = x ∧ r.app _ e = ψ ∧ IsLocallyCoCartesianEdge r e := by
  obtain ⟨n, rfl⟩ := exists_eq_pt s
  have hx' : x ∈ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff, NatTrans.comp_app_apply, ← hx, δ_naturality_apply, hψ]
    exact δ_comp_σ_succ_apply (n := 0) (i := 0) _
  have hψ' : ψ ∈ (fibre p (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hψ.symm⟩
  obtain ⟨e, he₁, he₂, he⟩ := (isCoCartesianFibration_fibreMap h n).2 ⟨x, hx'⟩ ⟨ψ, hψ'⟩
    (Subtype.ext hx)
  refine ⟨e.1, congrArg Subtype.val he₁, congrArg Subtype.val he₂, ?_⟩
  exact (LocallyCoCartesian.iff_of_isPullback (isPullback_fibreMap_ι r rfl _) e).1
    ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_fibreMap h n) e).1 he)

/-- **A left-tensored infinity-category is a locally coCartesian fibration** over the monoidal
infinity-category: every morphism has a locally coCartesian lift with a given source. -/
theorem exists_isLocallyCoCartesianEdge (h : IsLeftTensored p r) (x : M _⦋0⦌) (φ : A _⦋1⦌)
    (hφ : A.δ 1 φ = r.app _ x) :
    ∃ e : M _⦋1⦌, M.δ 1 e = x ∧ r.app _ e = φ ∧ IsLocallyCoCartesianEdge r e := by
  have hA : Quasicategory A := h.isIsofibration.2.1
  have hr : InnerFibration r := h.isIsofibration.2.2.1
  obtain ⟨g, hg, hgp, hgc⟩ := h.isCoCartesianFibration.2 x (p.app _ φ) (by
    rw [← δ_naturality_apply, hφ]; rfl)
  have hrg := h.isCoCartesianEdge_map g hgc
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hrg.exists_two_simplex φ (by rw [hφ, ← δ_naturality_apply, hg])
    ((NDelta.{u} 1).σ 1 (p.app _ φ)) ((δ_comp_σ_succ_apply 1 _).trans hgp.symm)
    (δ_comp_σ_self_apply 1 _)
  obtain ⟨k, hk, hkr, hkc⟩ := exists_isLocallyCoCartesianEdge_fibre h (M.δ 0 g) (A.δ 0 σ)
    ((NDelta.{u} 1).δ 0 (p.app _ φ))
    (by rw [δ_naturality_apply, hσ]
        exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (A.δ 0) hσ₂).trans (δ_naturality_apply r 0 g).symm))
  obtain ⟨t, ht₂, ht₀, ht⟩ := exists_triangle_over (q := r) g k hk.symm σ hσ₂ hkr.symm
  refine ⟨M.δ 1 t, ?_, ?_, ?_⟩
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) t).trans ((congrArg (M.δ 1) ht₂).trans hg)
  · rw [δ_naturality_apply, ht, hσ₁]
  · refine (LocallyCoCartesian.iff_of_triangle hr t ?_).2 (by rwa [ht₀])
    rw [ht₂]
    exact hgc.of_comp hr hrg

/-- In a fibre over `N(Δᵒᵖ)` an edge is locally coCartesian exactly when its composite with the
projection of its end to the marked entry is coCartesian. -/
theorem isLocallyCoCartesianEdge_iff_fibre (h : IsLeftTensored p r) {x x' m : M _⦋0⦌}
    {k : Edge x x'} {ρ : Edge x' m} {d : Edge x m} (t : Edge.CompStruct k ρ d) (n : ℕ)
    (hρ : IsCoCartesianEdge (r ≫ p) ρ.edge)
    (hn : (r ≫ p).app _ ρ.edge = (NDelta.lastVertexEdge n).edge)
    (hk : (r ≫ p).app _ k.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋n⦌))
    (hd : (r ≫ p).app _ d.edge = (NDelta.lastVertexEdge n).edge) :
    IsLocallyCoCartesianEdge r k.edge ↔ IsCoCartesianEdge (r ≫ p) d.edge := by
  have hq := h.isCoCartesianFibration
  have hM := hq.1
  have hMq : Quasicategory M := h.isIsofibration.1
  have hp := h.isDeltaMonoidal.isCoCartesianFibration.1
  have hU : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  obtain ⟨F, hF, hE⟩ := h.segal n
  have hmem : k.edge ∈ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hk.symm⟩
  let k' : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋1⦌ := ⟨k.edge, hmem⟩
  have key : IsLocallyCoCartesianEdge r k.edge ↔
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge (F.app _ k') := by
    have hi := (isCoCartesianFibration_fibreMap h n).1
    have e : lift (fibreMap (p := r ≫ p) (q := p) r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F ≫
      fst _ _ = fibreMap (p := r ≫ p) (q := p) r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
      lift_fst _ _
    have hi' : InnerFibration (lift (fibreMap (p := r ≫ p) (q := p) r rfl
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F ≫ fst _ _) := by rwa [e]
    have := innerFibration_fst (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})
      (tensoredUnderlying p r : SSet.{u})
    have h₃ := FoundationalLemmas.isCoCartesianEdge_app_iff (p := fst _ _) hE k'
    rw [e, isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_fibreMap h n),
      LocallyCoCartesian.iff_of_isPullback (isPullback_fibreMap_ι (p := r ≫ p) r rfl
        (NDelta.pt fun _ => ⦋n⦌)) k'] at h₃
    exact h₃.symm.trans ⟨isInvertibleEdge_snd_of_isCoCartesianEdge,
      fun hi => isCoCartesianEdge_fst_of_invertible (e := (lift _ F).app _ k') hi⟩
  rw [key]
  have hS : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨fun hi => hF.isCoCartesianEdge_of_compStruct hq (Edge.mk' k') hi rfl hρ hn ⟨t⟩,
    fun hc => (isInvertibleEdge_iff_edge ((Edge.mk' k').map F)).1 ?_⟩
  have hM' : InnerFibration (Y := nerve (DeltaN.{u} 1)ᵒᵖ) (r ≫ p) := hM
  refine IsAssociatedFunctor.isInvertibleEdge_map (D := (DeltaN.{u} 1)ᵒᵖ) (p := r ≫ p) hF
    (Edge.mk' k') (e := d) (e' := ρ) (l := k) (r := Edge.id m) hc hρ hd hn rfl ?_ ?_ ?_
  · refine (σ_naturality_apply (r ≫ p) 0 m).trans (congrArg ((NDelta.{u} 1).σ 0) ?_)
    exact (ρ.map (r ≫ p)).tgt_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 0) hn).trans
      (NDelta.lastVertexEdge n).tgt_eq)
  · exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans ((TwoCells.nonempty_compStruct_iff k ρ d).1 ⟨t⟩).symm
  · exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id m)

/-- **The transport of the locally coCartesian fibration**: a morphism is locally coCartesian
exactly when its composite with the projection of its end to the marked entry is coCartesian over
`N(Δᵒᵖ)`.  So along a morphism over `α : [n] → [m]` the marked entry is multiplied by the entries
after `α n`. -/
theorem isLocallyCoCartesianEdge_iff (h : IsLeftTensored p r) {x x' m : M _⦋0⦌} {e : Edge x x'}
    {ρ : Edge x' m} {d : Edge x m} (t : Edge.CompStruct e ρ d) (n : ℕ)
    (hρ : IsCoCartesianEdge (r ≫ p) ρ.edge)
    (hn : (r ≫ p).app _ ρ.edge = (NDelta.lastVertexEdge n).edge) :
    IsLocallyCoCartesianEdge r e.edge ↔ IsCoCartesianEdge (r ≫ p) d.edge := by
  have hq := h.isCoCartesianFibration
  have hM := hq.1
  have hA : Quasicategory A := h.isIsofibration.2.1
  have hMq : Quasicategory M := h.isIsofibration.1
  have hr : InnerFibration r := h.isIsofibration.2.2.1
  have hS : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨g, hg, hgp, hgc⟩ := hq.2 x ((r ≫ p).app _ e.edge) (e.map (r ≫ p)).src_eq
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hgc.exists_two_simplex e.edge (e.src_eq.trans hg.symm)
    ((NDelta.{u} 1).σ 1 ((r ≫ p).app _ e.edge)) ((δ_comp_σ_succ_apply 1 _).trans hgp.symm)
    (δ_comp_σ_self_apply 1 _)
  let G : Edge x (M.δ 0 g) := Edge.mk g hg rfl
  let K : Edge (M.δ 0 g) x' := Edge.mk (M.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      (congrArg (M.δ 0) hσ₂))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans ((congrArg (M.δ 0) hσ₁).trans e.tgt_eq))
  let U : Edge.CompStruct G K e := Edge.CompStruct.mk σ hσ₂ rfl hσ₁
  have hx' : (r ≫ p).app _ x' = NDelta.pt fun _ => ⦋n⦌ :=
    (ρ.map (r ≫ p)).src_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 1) hn).trans
      (NDelta.lastVertexEdge n).src_eq)
  have hK : (r ≫ p).app _ K.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋n⦌) := by
    rw [← hx']
    refine (δ_naturality_apply (r ≫ p) 0 σ).trans ((congrArg ((NDelta.{u} 1).δ 0) hσ).trans ?_)
    exact (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans
      (congrArg ((NDelta.{u} 1).σ 0) (e.map (r ≫ p)).tgt_eq)
  obtain ⟨w, hw₂, hw₀, hw⟩ := exists_triangle_over (q := r ≫ p) K.edge ρ.edge
    (K.tgt_eq.trans ρ.src_eq.symm) ((NDelta.{u} 1).σ 0 ((r ≫ p).app _ ρ.edge))
    ((δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans (by
      rw [hK]
      exact congrArg ((NDelta.{u} 1).σ 0) ((ρ.map (r ≫ p)).src_eq.trans hx')))
    (δ_comp_σ_self_apply 0 _)
  let D : Edge (M.δ 0 g) m := Edge.mk (M.δ 1 w)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) w).trans ((congrArg (M.δ 1) hw₂).trans K.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) w).symm.trans
      ((congrArg (M.δ 0) hw₀).trans ρ.tgt_eq))
  let T : Edge.CompStruct K ρ D := Edge.CompStruct.mk w hw₂ hw₀ rfl
  have hD : (r ≫ p).app _ D.edge = (NDelta.lastVertexEdge n).edge :=
    (δ_naturality_apply (r ≫ p) 1 w).trans ((congrArg ((NDelta.{u} 1).δ 1) hw).trans
      ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans hn))
  obtain ⟨Z⟩ := (TwoCells.nonempty_compStruct_iff G D d).2 (by
    rw [← (TwoCells.nonempty_compStruct_iff K ρ D).1 ⟨T⟩, ← Category.assoc,
      (TwoCells.nonempty_compStruct_iff G K e).1 ⟨U⟩,
      (TwoCells.nonempty_compStruct_iff e ρ d).1 ⟨t⟩])
  have h₁ := LocallyCoCartesian.iff_of_triangle hr σ
    (hσ₂.symm ▸ hgc.of_comp hr (h.isCoCartesianEdge_map g hgc))
  rw [hσ₁] at h₁
  refine h₁.trans ((isLocallyCoCartesianEdge_iff_fibre h T n hρ hn hK hD).trans ⟨fun hc => ?_,
    fun hc => ?_⟩)
  · exact Z.d₁ ▸ IsCoCartesianEdge.long_of_triangle hM Z.simplex (Z.d₂.symm ▸ hgc)
      (Z.d₀.symm ▸ hc)
  · exact Z.d₀ ▸ IsCoCartesianEdge.second_of_triangle hM Z.simplex (Z.d₂.symm ▸ hgc)
      (Z.d₁.symm ▸ hc)

end FurtherTheory.LeftTensored
