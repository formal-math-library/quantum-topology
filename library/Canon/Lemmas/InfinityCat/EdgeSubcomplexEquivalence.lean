import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Equivalences and subcategories cut out by edges

Let `Q` be a set of edges of a quasicategory that is closed under composition and contains the
invertible edges out of its objects.  An equivalence restricts to an equivalence from the
subcategory cut out by the preimage of `Q` to the one cut out by `Q`.

## Main results

* `InfinityCat.isInvertibleEdge_edgeSubcomplex`: invertible edges of such a subcategory.
* `InfinityCat.IsEquivalence.exists_restrict_edgeSubcomplex`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A simplex of dimension at least two lies in the subset cut out by edges when its faces do. -/
theorem mem_edgeSubcomplex_of_faces {P : Set (X _⦋1⦌)} {n : ℕ} (t : X _⦋n + 2⦌)
    (h : ∀ i, X.δ i t ∈ (edgeSubcomplex X P).obj (op ⦋n + 1⦌)) :
    t ∈ (edgeSubcomplex X P).obj (op ⦋n + 2⦌) := by
  intro e
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 3), ∀ l, e.toOrderHom l ≠ i := by
    by_contra! hc
    have := Fintype.card_le_of_surjective e.toOrderHom hc
    simp only [Fintype.card_fin] at this
    change n + 3 ≤ 2 at this
    omega
  have he := h i (SimplexCategory.factor_δ e i)
  rwa [← SimplexCategory.factor_δ_spec e i hi, op_comp, Functor.map_comp_apply]

/-- An edge between vertices of the subset cut out by edges lies in it when it is one of them. -/
theorem edge_mem_edgeSubcomplex {P : Set (X _⦋1⦌)} {x y : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌}
    (e : Edge x.1 y.1) (he : e.edge ∈ P) : e.edge ∈ (edgeSubcomplex X P).obj (op ⦋1⦌) := by
  intro θ
  by_cases h : Function.Surjective θ.toOrderHom
  · have hθ : θ = 𝟙 _ := by
      have : Epi θ := SimplexCategory.epi_iff_surjective.2 h
      exact SimplexCategory.eq_id_of_epi θ
    rwa [hθ, op_id, Functor.map_id_apply]
  · simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨i, hi⟩ := h
    rw [← SimplexCategory.factor_δ_spec θ i hi, op_comp, Functor.map_comp_apply]
    have hv : X.δ i e.edge ∈ (edgeSubcomplex X P).obj (op ⦋0⦌) := by
      fin_cases i
      · exact (congrArg (· ∈ (edgeSubcomplex X P).obj (op ⦋0⦌)) e.tgt_eq).mpr y.2
      · exact (congrArg (· ∈ (edgeSubcomplex X P).obj (op ⦋0⦌)) e.src_eq).mpr x.2
    exact hv _

/-- An edge of the subset cut out by edges is invertible there when it is so in the quasicategory
and its inverses belong to the edges. -/
theorem isInvertibleEdge_edgeSubcomplex [Quasicategory X] {P : Set (X _⦋1⦌)}
    {x y : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map (edgeSubcomplex X P).ι))
    (hinv : ∀ g : Edge y.1 x.1, IsInvertibleEdge g → g.edge ∈ P) : IsInvertibleEdge e := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  have hI : IsInvertibleEdge I.inv := ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  let g : Edge y x := Edge.mk ⟨I.inv.edge, edge_mem_edgeSubcomplex I.inv (hinv _ hI)⟩
    (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
  have key : ∀ {a b c : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌} (r : Edge a b) (s : Edge b c)
      (t : Edge a c), Edge.CompStruct (r.map (edgeSubcomplex X P).ι)
        (s.map (edgeSubcomplex X P).ι) (t.map (edgeSubcomplex X P).ι) →
      Nonempty (Edge.CompStruct r s t) := fun r s t τ =>
    ⟨Edge.CompStruct.mk ⟨τ.simplex, mem_edgeSubcomplex_of_faces _ fun i => by
      fin_cases i
      · exact τ.d₀ ▸ s.edge.2
      · exact τ.d₁ ▸ t.edge.2
      · exact τ.d₂ ▸ r.edge.2⟩ (Subtype.ext τ.d₂) (Subtype.ext τ.d₀) (Subtype.ext τ.d₁)⟩
  exact ⟨g, g, key e g (Edge.id x) I.homInvId, key g e (Edge.id y) I.invHomId⟩

open SSet.Truncated.HomotopyCategory (homMk) in
/-- An edge that invertible edges connect with one of a set closed under composition, with the
invertible edges out of its objects, belongs to the set. -/
theorem mem_of_invertible_square [Quasicategory Y] {Q : Set (Y _⦋1⦌)}
    (hcomp : ∀ t : Y _⦋2⦌, Y.δ 2 t ∈ Q → Y.δ 0 t ∈ Q → Y.δ 1 t ∈ Q)
    (hinv : ∀ {a b : Y _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → Y.σ 0 a ∈ Q →
      e.edge ∈ Q ∧ Y.σ 0 b ∈ Q) {a b a' b' : Y _⦋0⦌} {e : Edge a b} {e' : Edge a' b'}
    {i : Edge a a'} {j : Edge b b'} (hi : IsInvertibleEdge i) (hj : IsInvertibleEdge j)
    (h : homMk (V := (truncation 2).obj Y) e.toTruncated ≫ homMk j.toTruncated =
      homMk i.toTruncated ≫ homMk e'.toTruncated)
    (ha : Y.σ 0 a' ∈ Q) (hb : Y.σ 0 b' ∈ Q) (he' : e'.edge ∈ Q) : e.edge ∈ Q := by
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨J⟩ := hj.nonempty_invStruct
  have hiQ := (hinv i hi (hinv I.inv ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ ha).2).1
  have hJQ := (hinv J.inv ⟨_, _, ⟨J.invHomId⟩, ⟨J.homInvId⟩⟩ hb).1
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (homMk (V := (truncation 2).obj Y) i.toTruncated ≫
    homMk e'.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i e' g).2 hg.symm
  have hJ := (TwoCells.nonempty_compStruct_iff j J.inv (Edge.id b)).1 ⟨J.homInvId⟩
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff g J.inv e).2 (by
    rw [hg, ← h, Category.assoc, hJ]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have hgQ := hcomp s.simplex (by rwa [s.d₂]) (by rwa [s.d₀])
  rw [s.d₁] at hgQ
  have heQ := hcomp t.simplex (by rwa [t.d₂]) (by rwa [t.d₀])
  rwa [t.d₁] at heQ

/-- **Restriction of an equivalence to subcategories cut out by edges.** -/
theorem IsEquivalence.exists_restrict_edgeSubcomplex {F : X ⟶ Y} (hF : IsEquivalence F)
    {P : Set (X _⦋1⦌)} {Q : Set (Y _⦋1⦌)} (hP : P = F.app _ ⁻¹' Q)
    (hcomp : ∀ t : Y _⦋2⦌, Y.δ 2 t ∈ Q → Y.δ 0 t ∈ Q → Y.δ 1 t ∈ Q)
    (hinv : ∀ {a b : Y _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → Y.σ 0 a ∈ Q →
      e.edge ∈ Q ∧ Y.σ 0 b ∈ Q) :
    ∃ F' : (edgeSubcomplex X P : SSet.{u}) ⟶ (edgeSubcomplex Y Q : SSet.{u}),
      F' ≫ (edgeSubcomplex Y Q).ι = (edgeSubcomplex X P).ι ≫ F ∧ IsEquivalence F' := by
  subst hP
  obtain ⟨hX, hY, G, ⟨η, η₀, η₁, hη⟩, ⟨ε, ε₀, ε₁, hε⟩⟩ := hF
  let V := edgeSubcomplex X (F.app _ ⁻¹' Q)
  let W := edgeSubcomplex Y Q
  have hW : ∀ w : (W : SSet.{u}) _⦋1⦌, w.1 ∈ Q := fun w => edge_mem_of_mem_edgeSubcomplex w.2
  have hV : ∀ w : (V : SSet.{u}) _⦋1⦌, F.app _ w.1 ∈ Q := fun w =>
    edge_mem_of_mem_edgeSubcomplex (P := F.app _ ⁻¹' Q) w.2
  have hσ : ∀ y : (W : SSet.{u}) _⦋0⦌, Y.σ 0 y.1 ∈ Q := fun y => hW ((W : SSet.{u}).σ 0 y)
  have hε' : ∀ y, IsInvertibleEdge (MapEdge.component ε ε₀ ε₁ y) := fun y =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε y)
  have hη' : ∀ x, IsInvertibleEdge (MapEdge.component η η₀ η₁ x) := fun x =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hη x)
  have hGF : ∀ w : (W : SSet.{u}) _⦋1⦌, F.app _ (G.app _ w.1) ∈ Q := fun w => by
    let e : Edge _ _ := Edge.mk' w.1
    have hn := MapEdge.edgeClass_component_natural ε ε₀ ε₁ e
    exact mem_of_invertible_square hcomp hinv (e := e.map (G ≫ F)) (e' := e.map (𝟙 Y))
      (i := MapEdge.component ε ε₀ ε₁ _) (j := MapEdge.component ε ε₀ ε₁ _)
      (hε' _) (hε' _) hn
      (hσ ((W : SSet.{u}).δ 1 w)) (hσ ((W : SSet.{u}).δ 0 w)) (hW w)
  let G' : (W : SSet.{u}) ⟶ V := Subcomplex.lift (W.ι ≫ G) (range_le_edgeSubcomplex _ _ hGF)
  let F' : (V : SSet.{u}) ⟶ W := Subcomplex.lift (V.ι ≫ F) (range_le_edgeSubcomplex _ _ hV)
  have hσV : ∀ x : (V : SSet.{u}) _⦋0⦌, Y.σ 0 (F.app _ x.1) ∈ Q := fun x => hσ (F'.app _ x)
  have hF' : F' ≫ W.ι = V.ι ≫ F := Subcomplex.lift_ι _ _
  have hG' : G' ≫ V.ι = W.ι ≫ G := Subcomplex.lift_ι _ _
  -- the homotopies restrict
  have hηV : Subcomplex.range (V.ι ▷ Δ[1] ≫ η) ≤ V := range_le_edgeSubcomplex _ _ fun w => by
    refine app_mem_of_homotopy (f := V.ι ≫ F) (g := V.ι ≫ F ≫ G ≫ F) (V.ι ▷ Δ[1] ≫ η ≫ F) ?_ ?_
      hcomp w (hV w.1) (hGF (F'.app _ w.1)) ?_
    · rw [ι₀_comp_assoc, reassoc_of% η₀]
    · rw [ι₁_comp_assoc, reassoc_of% η₁]
    · refine (congrArg (· ∈ Q) ?_).mp (hinv _ ((hη' ((V : SSet.{u}).δ 0 w.1).1).map F)
        (hσV ((V : SSet.{u}).δ 0 w.1))).1
      rw [Edge.map_edge, MapEdge.component_edge, MapEdge.component_edge]
      rfl
  have hεW : Subcomplex.range (W.ι ▷ Δ[1] ≫ ε) ≤ W := range_le_edgeSubcomplex _ _ fun w => by
    refine app_mem_of_homotopy (f := W.ι ≫ G ≫ F) (g := W.ι) (W.ι ▷ Δ[1] ≫ ε) ?_ ?_
      hcomp w (hGF w.1) (hW w.1) ?_
    · rw [ι₀_comp_assoc, ε₀]
    · rw [ι₁_comp_assoc, ε₁, Category.comp_id]
    · refine (congrArg (· ∈ Q) ?_).mp (hinv _ (hε' ((W : SSet.{u}).δ 0 w.1).1)
        (hσV (G'.app _ ((W : SSet.{u}).δ 0 w.1)))).1
      rw [MapEdge.component_edge, MapEdge.component_edge]
      rfl
  refine ⟨F', hF', quasicategory_edgeSubcomplex _ fun t h₂ h₀ => ?_,
    quasicategory_edgeSubcomplex _ hcomp, G',
    ⟨Subcomplex.lift _ hηV, ?_, ?_, fun x => ?_⟩, ⟨Subcomplex.lift _ hεW, ?_, ?_, fun x => ?_⟩⟩
  · rw [Set.mem_preimage, SSet.δ_naturality_apply] at h₂ h₀ ⊢
    exact hcomp _ h₂ h₀
  · rw [← cancel_mono V.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, η₀, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, η₁, Category.assoc,
      hG', reassoc_of% hF']
  · refine isInvertibleEdge_edgeSubcomplex _ (isInvertibleEdge_of_edge_eq
      (f := MapEdge.component η η₀ η₁ x.1) ?_ (hη' _)) fun g hg =>
        (hinv _ (hg.map F) (hσV _)).1
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ V.ι)
    rw [Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc, const_comp]
    rfl
  · rw [← cancel_mono W.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, ε₀, Category.assoc,
      hF', reassoc_of% hG']
  · rw [← cancel_mono W.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, ε₁, Category.comp_id,
      Category.id_comp]
  · refine isInvertibleEdge_edgeSubcomplex _ (isInvertibleEdge_of_edge_eq
      (f := MapEdge.component ε ε₀ ε₁ x.1) ?_ (hε' _)) fun g hg => (hinv _ hg (hσ _)).1
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ W.ι)
    rw [Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc, const_comp]
    rfl

end InfinityCat
