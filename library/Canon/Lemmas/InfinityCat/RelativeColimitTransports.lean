import Canon.Lemmas.FurtherTheory.ProductTensor.InvertibleEnds
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.RelativeConesFibration
import Canon.Lemmas.InfinityCat.RelativeFamilies
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Relative colimits are colimits that the transports preserve

Let `q` be a coCartesian fibration over a quasicategory.  If every diagram of a shape in a fibre has
a colimit relative to `q`, then the fibres have colimits of that shape and the functors associated
to the edges of the base preserve them (Lurie, *Higher topos theory*, Proposition 4.3.1.10).  A cone
pushed forward along coCartesian edges is the target of a coCartesian edge over the diagrams, so it
is again initial over its diagram.

## Main results

* `InfinityCat.IsInitialOver.of_isCoCartesianEdge`
* `InfinityCat.relativeCones.IsCoCartesianPath.isCoCartesianEdge`
* `InfinityCat.hasColimits_and_preserves_of_isInitialOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- An edge between vertices that are initial over a map is coCartesian. -/
theorem IsInitialOver.isCoCartesianEdge {Z W : SSet.{u}} {π : Z ⟶ W} {e : Z _⦋1⦌}
    (h₁ : IsInitialOver π (Z.δ 1 e)) (h₀ : IsInitialOver π (Z.δ 0 e)) :
    IsCoCartesianEdge π e := by
  intro n σ₀ τ hσ₀ he
  have hA : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌,
      b ∈ (Λ[n + 2, 0] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [SSet.horn_obj_zero]
    trivial
  refine IsInitialOver.exists_extension _ hA σ₀ τ hσ₀ fun m b _ hb => ?_
  rw [mem_horn_iff, not_not] at hb
  obtain ⟨l, hl⟩ := ((Set.ext_iff.1 hb 1).2 trivial).resolve_right
    (show (1 : Fin (n + 3)) ≠ 0 by simp)
  have hl₀ : stdSimplex.asOrderHom b 0 ≤ 1 :=
    ((stdSimplex.asOrderHom b).monotone (Fin.zero_le l)).trans hl.le
  rw [← he, ← δ_naturality_apply] at h₀ h₁
  obtain h | h := hl₀.eq_or_lt
  · refine (congrArg (fun v => IsInitialOver π (σ₀.app _ v)) ?_).mpr h₀
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    exact h
  · refine (congrArg (fun v => IsInitialOver π (σ₀.app _ v)) ?_).mpr h₁
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    exact (Fin.lt_one_iff _).1 h

/-- The target of a coCartesian edge out of a vertex that is initial over a map is initial too, as
soon as some vertex with the same image is. -/
theorem IsInitialOver.of_isCoCartesianEdge {Z W : SSet.{u}} [Quasicategory W] {π : Z ⟶ W}
    [InnerFibration π] {e : Z _⦋1⦌} (he : IsCoCartesianEdge π e)
    (h : IsInitialOver π (Z.δ 1 e)) {z : Z _⦋0⦌} (hz : IsInitialOver π z)
    (hπ : π.app _ z = π.app _ (Z.δ 0 e)) : IsInitialOver π (Z.δ 0 e) := by
  have := quasicategory_of_innerFibration π
  obtain ⟨e', he'⟩ := h.exists_edge (z' := z) (Edge.mk (π.app _ e)
    (δ_naturality_apply π 1 e).symm ((δ_naturality_apply π 0 e).symm.trans hπ.symm))
  obtain ⟨T, hT₂, hT₁, hT⟩ := he.exists_two_simplex e'.edge e'.src_eq (W.σ 1 (π.app _ e))
    (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans he'.symm)
  have hm := IsCoCartesianEdge.second_of_triangle ‹_› T (hT₂.symm ▸ he) (hT₁.symm ▸
    IsInitialOver.isCoCartesianEdge (e'.src_eq.symm ▸ h) (e'.tgt_eq.symm ▸ hz))
  obtain ⟨I⟩ := hm.invStruct_of_degenerate (s := W.δ 0 (π.app _ e)) (by
    rw [δ_naturality_apply, hT]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  have h₁ : Z.δ 1 (Z.δ 0 T) = Z.δ 0 e := by
    rw [← hT₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm
  have h₀ : Z.δ 0 (Z.δ 0 T) = z := by
    rw [← e'.tgt_eq, ← hT₁]
    exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T
  rw [← h₁]
  exact IsInitialOver.of_invertible_edge I.inv
    ((isInvertibleEdge_iff_edge _).2 ⟨I.invStructInv.ofEq rfl⟩) (h₀.symm ▸ hz)

namespace relativeCones

variable {X S L : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **A transport of a cone is a coCartesian edge over the diagrams.** -/
theorem IsCoCartesianPath.isCoCartesianEdge (hq : IsCoCartesianFibration q)
    {c : Δ[1] ⟶ relativeCones q L} (hc : IsCoCartesianPath c) :
    IsCoCartesianEdge (toDiagrams q L) (SSet.yonedaEquiv c) := by
  intro n σ τ hσ he
  let Λ : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, 0]
  let v : Δ[n + 2] ⟶ S := relativeDiagrams.base τ
  have hσv : apex σ ≫ q = Λ.ι ≫ v := by
    rw [← base_comp_toDiagrams, hσ]
    exact Category.assoc _ _ _
  -- the apexes
  obtain ⟨w, hw, hwq⟩ := hc.1 n (apex σ) v hσv (by
    rw [SSet.yonedaEquiv_comp, ← he]
    rfl)
  -- the cones, on the horn and at the ends
  let T : (L ⊗ Δ[n + 2] : SSet.{u}).Subcomplex := Λ.preimage (snd L Δ[n + 2])
  let ε : (T : SSet.{u}) ⟶ L ⊗ (Λ : SSet.{u}) :=
    lift (T.ι ≫ fst _ _) (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨b, rfl⟩
      exact b.2))
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds T (ε ▷ Δ[1] ≫ cone σ)
    (relativeDiagrams.diagram τ) (snd _ _ ≫ w)
    (by
      rw [ι₀_comp_assoc, ← diagram_comp_toDiagrams, hσ, relativeDiagrams.diagram_natural]
      ext d b
      rfl)
    (by
      rw [ι₁_comp_assoc, ι₁_cone]
      ext d b
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) (ε.app d b).2).symm)
  let U : ((L ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hf : f ≫ q = U.ι ≫ fst _ _ ≫ snd L _ ≫ v := by
    ext d ⟨⟨b, t⟩, hbt⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with h | h
    · obtain ⟨k, hk⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases k
      · exact (congrArg (q.app d) (hf₀ d ⟨(b, t), hbt⟩ hk)).trans
          (congrArg (fun φ : L ⊗ Δ[n + 2] ⟶ S => φ.app d b) (relativeDiagrams.diagram_comp τ))
      · exact (congrArg (q.app d) (hf₁ d ⟨(b, t), hbt⟩ hk)).trans
          (congrArg (fun φ : Δ[n + 2] ⟶ S => φ.app d b.2) hwq)
    · refine (congrArg (q.app d) (hfG d ⟨(b, t), hbt⟩ h)).trans ?_
      exact (congrArg (fun φ : (L ⊗ (Λ : SSet.{u})) ⊗ Δ[1] ⟶ S =>
          φ.app d ((ε.app d ⟨b, h⟩), t)) (cone_comp σ)).trans
        (congrArg (fun φ : (Λ : SSet.{u}) ⟶ S => φ.app d (ε.app d ⟨b, h⟩).2) hσv)
  let A : (L ⊗ Δ[1] : SSet.{u}).Subcomplex := (∂Δ[1] : Subcomplex.{u} _).preimage (snd L Δ[1])
  let s : (A.unionProd Λ : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift ((A.unionProd Λ).ι ≫ cylinderSwapInv L Δ[n + 2]) (by
      rintro d _ ⟨⟨⟨⟨l, t⟩, y⟩, h⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 h).symm)
  obtain ⟨F, hF, hFq⟩ := hq.exists_relative_family_horn_filler A (s ≫ f) (snd _ _ ≫ v)
    (by
      rw [Category.assoc, hf]
      rfl)
    (fun k => by
      have hj : SSet.yonedaEquiv.symm (hornInitialEdge n) ≫ σ = c :=
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he])
      have hk := hc.2 k
      rw [← hj, Category.assoc, MonoidalClosed.uncurry_natural_left, SSet.yonedaEquiv_comp] at hk
      have h : ((L.σ 0 k.1, (hornInitialEdge n).1) : (L ⊗ Δ[n + 2] : SSet.{u}) _⦋1⦌) ∈ T.obj _ :=
        (hornInitialEdge n).2
      refine (congrArg (IsCoCartesianEdge q) ((hfG _ _ h).trans ?_)).mpr hk
      exact congrArg ((MonoidalClosed.uncurry (σ ≫ pullback.fst _ _)).app _)
        (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (L ⊗ Δ[1] : SSet.{u}).map φ.op k)
          (Subsingleton.elim _ _)) (yonedaEquiv_symm_app_id _).symm))
  have hval : ∀ d (y : (L ⊗ Δ[n + 2] : SSet.{u}).obj d) t (h : (y, t) ∈ U.obj d),
      F.app d ((y.1, t), y.2) = f.app d ⟨(y, t), h⟩ := fun d y t h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨((y.1, t), y.2),
      (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 h).symm⟩
  have hend : ∀ (k : Fin 2) d (b : (L ⊗ Δ[n + 2] : SSet.{u}).obj d),
      ((b, endSimplex d k) : ((L ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).obj d) ∈ U.obj d := fun k d b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨g, hg, hgw⟩ := exists_hom (p := q) (cylinderSwap L Δ[n + 2] ≫ F) w
    (by
      ext d b
      exact (hval d b _ (hend 1 d b)).trans (hf₁ d _ rfl))
    (by rw [Category.assoc, hFq, hwq, lift_snd_assoc, Category.assoc])
  refine ⟨g, hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [cone_natural, hg]
    ext d ⟨⟨l, y⟩, t⟩
    have h : ((l, y.1) : (L ⊗ Δ[n + 2] : SSet.{u}).obj d) ∈ T.obj d := y.2
    exact (hval d _ t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))).trans (hfG d _ h)
  · rw [apex, Category.assoc]
    exact (congrArg (Λ.ι ≫ ·) hgw).trans hw
  · rw [diagram_comp_toDiagrams, hg]
    ext d b
    exact (hval d b _ (hend 0 d b)).trans (hf₀ d _ rfl)
  · rw [base_comp_toDiagrams, hgw, hwq]

/-- The target of a transport of cones is initial over its diagram when the source is, as soon as
some cone on the same diagram is. -/
theorem IsCoCartesianPath.isInitialOver (hq : IsCoCartesianFibration q)
    {c : Δ[1] ⟶ relativeCones q L} (hc : IsCoCartesianPath c)
    (h : IsInitialOver (toDiagrams q L) (c.app _ (stdSimplex.obj₀Equiv.symm 0)))
    {z : (relativeCones q L) _⦋0⦌} (hz : IsInitialOver (toDiagrams q L) z)
    (hzc : (toDiagrams q L).app _ z =
      (toDiagrams q L).app _ (c.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    IsInitialOver (toDiagrams q L) (c.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  have := hq.1
  have := quasicategory_relativeDiagrams (p := q) (L := L)
  have := innerFibration_toDiagrams (p := q) (L := L)
  rw [← δ_one_yonedaEquiv] at h
  rw [← δ_zero_yonedaEquiv] at hzc ⊢
  exact IsInitialOver.of_isCoCartesianEdge (hc.isCoCartesianEdge hq) h hz hzc

omit [Quasicategory S] in
/-- The start of the cone of a vertex over a diagram of a family. -/
theorem ι₀_coneAt {T : SSet.{u}} (D : T ⟶ relativeDiagrams q L) {t : T _⦋0⦌}
    {z : (relativeCones q L) _⦋0⦌} (hz : (toDiagrams q L).app _ z = D.app _ t) :
    ι₀ ≫ coneAt z = lift (𝟙 L) (SSet.const t) ≫ relativeDiagrams.diagram D := by
  have h : (SSet.const z : L ⟶ relativeCones q L) ≫ toDiagrams q L = SSet.const t ≫ D := by
    rw [const_comp, const_comp, hz]
  have h' := congrArg (lift (𝟙 L) (𝟙 L) ≫ relativeDiagrams.diagram ·) h
  simp only [relativeDiagrams.diagram_natural, lift_whiskerLeft_assoc, Category.id_comp] at h'
  rw [coneAt, ι₀_comp_assoc, ← diagram_comp_toDiagrams, Category.id_comp, h']

omit [Quasicategory S] in
/-- The apex of a vertex over a diagram of a family lies over the base of the diagram. -/
theorem app_apexAt {T : SSet.{u}} (D : T ⟶ relativeDiagrams q L) {t : T _⦋0⦌}
    {z : (relativeCones q L) _⦋0⦌} (hz : (toDiagrams q L).app _ z = D.app _ t) :
    q.app _ (apexAt z) = (relativeDiagrams.base D).app _ t :=
  (congrArg (fun φ : relativeCones q L ⟶ S => φ.app _ z) (base_comp_toDiagrams (𝟙 _))).symm.trans
    (congrArg ((pullback.snd _ _ : relativeDiagrams q L ⟶ S).app _) hz)

omit [Quasicategory S] in
/-- The cone of a vertex is a cocone of the fibre of its apex. -/
theorem exists_eq_coneAt (z : (relativeCones q L) _⦋0⦌) {s : S _⦋0⦌}
    (hs : q.app _ (apexAt z) = s) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) (x : (fibre q s : SSet.{u}) _⦋0⦌),
      h ≫ (fibre q s).ι = coneAt z ∧ x.1 = apexAt z := by
  have h : coneAt z ≫ q = SSet.const s := by
    rw [coneAt, Category.assoc, cone_comp, whiskerRight_fst_assoc, lift_snd_assoc, const_comp,
      comp_const, ← hs]
    rfl
  exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h), ⟨apexAt z, (vertex_mem_fibre_iff _ _ _).2 hs⟩,
    Subcomplex.lift_ι _ _, rfl⟩

end relativeCones

open relativeCones

/-- **Relative colimits give colimits in the fibres that the transports preserve.** -/
theorem hasColimits_and_preserves_of_isInitialOver {X S L : SSet.{u}} [Quasicategory S]
    {q : X ⟶ S} (hq : IsCoCartesianFibration q)
    (hL : ∀ w : (relativeDiagrams q L) _⦋0⦌, ∃ z, (relativeCones.toDiagrams q L).app _ z = w ∧
      IsInitialOver (relativeCones.toDiagrams q L) z) :
    (∀ s : S _⦋0⦌, HasColimitsOfShape L (fibre q s : SSet.{u})) ∧
      ∀ {s t : S _⦋0⦌} (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
        IsAssociatedFunctor q f F → PreservesColimitsOfShape L F := by
  have := hq.1
  refine ⟨fun s d => ?_, fun {s t} f F hF => preservesColimitsOfShape_of_exists F fun d => ?_⟩
  · obtain ⟨D, hD, hDs⟩ := relativeDiagrams.exists_hom (p := q) (T := Δ[0])
      (fst L Δ[0] ≫ d ≫ (fibre q s).ι) (SSet.const s)
      (by rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, comp_const])
    obtain ⟨z, hz, hi⟩ := hL (D.app _ (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨h, x, hh, hx⟩ := exists_eq_coneAt z
      ((app_apexAt D hz).trans (by rw [hDs, const_app_vertex]))
    exact ⟨h, x, (cancel_mono (fibre q s).ι).1
      (by rw [Category.assoc, hh, ι₀_coneAt D hz, hD, lift_fst_assoc, Category.id_comp]),
      IsColimitInFibre.of_isInitialOver hi s h x hh hx⟩
  · obtain ⟨Φ, ⟨hΦq, hΦe⟩, hΦ₀, hΦ₁⟩ := id hF
    obtain ⟨D, hD, hDf⟩ := relativeDiagrams.exists_hom (p := q) (d ▷ Δ[1] ≫ Φ)
      (SSet.yonedaEquiv.symm f.edge) (by rw [Category.assoc, hΦq, whiskerRight_snd_assoc])
    obtain ⟨z, hz, hzi⟩ := hL (D.app _ (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨c, hc₀, hcD, hc⟩ := exists_isCoCartesianPath hq D z hz fun l => by
      convert hΦe (d.app _ l) using 2
      rw [hD, lift_whiskerRight_assoc, const_comp]
    obtain ⟨z', hz', hzi'⟩ := hL (D.app _ (stdSimplex.obj₀Equiv.symm 1))
    have hi := hc.isInitialOver hq (hc₀.symm ▸ hzi) hzi' (by rw [hz', ← hcD]; rfl)
    obtain ⟨k, x, hk, hx⟩ := exists_eq_coneAt z ((app_apexAt D hz).trans (by
      rw [hDf, yonedaEquiv_symm_app_zero, f.src_eq]))
    obtain ⟨h, y, hh, hy⟩ := exists_eq_coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 1))
      ((app_apexAt (t := stdSimplex.obj₀Equiv.symm 1) D (by rw [← hcD]; rfl)).trans (by
        rw [hDf, yonedaEquiv_symm_app_one, f.tgt_eq]))
    have hkx := IsColimitInFibre.of_isInitialOver hzi s k x hk hx
    obtain ⟨M, e, hM, he, hM₀, hM₁, hMe⟩ := exists_homotopy_of_isCoCartesianPath hq c hc f
      (by rw [← base_comp_toDiagrams, hcD, hDf, Equiv.apply_symm_apply]) hF (hc₀.symm ▸ hk)
      (hc₀.symm ▸ hx) hkx.1 hh hy
    refine ⟨k, x, ?_, hkx, ?_⟩
    · rw [← cancel_mono (fibre q s).ι, Category.assoc, hk, ι₀_coneAt D hz, hD, ← hΦ₀]
      exact ι₀_comp_assoc d Φ
    · rw [← hM₁]
      refine (FurtherTheory.isColimitCocone_ends_iff hM he hMe).1 ?_
      rw [hM₀]
      exact IsColimitInFibre.of_isInitialOver hi t h y hh hy

end InfinityCat
