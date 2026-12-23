import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Face pairs and transports

Two transports along the faces `[0] → [1]` give every object over `[1]` a face pair.  Any face
pair at an object differs from that one by equivalences of the fibre over `[0]`, so an edge into
the object gives edges between the faces that complete the two squares: its transports followed by
these equivalences (Lurie, *Higher topos theory*, Section 2.4.1).

## Main results

* `InfinityCat.IsCoCartesianEdge.exists_fibre_comparison`: coCartesian edges with one source over
  one edge differ by an equivalence of the fibre.
* `InfinityCat.FacePair.ofTransports`: the face pairs of two transports.
* `InfinityCat.FacePair.exists_squares`: the squares of an edge into a face pair.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- **CoCartesian edges with one source over one edge differ by an equivalence of the fibre** in
the homotopy category of the total space. -/
theorem IsCoCartesianEdge.exists_fibre_comparison {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) [Quasicategory X] {a : X _⦋0⦌}
    {t : (nerve D) _⦋0⦌}
    {b c : (fibre p t : SSet.{u}) _⦋0⦌} {e : Edge a b.1} (he : IsCoCartesianEdge p e.edge)
    {e' : Edge a c.1} (he' : IsCoCartesianEdge p e'.edge)
    (h : p.app _ e.edge = p.app _ e'.edge) :
    ∃ s : Edge b c, IsIso (HomotopyCategory.homMk s.toTruncated) ∧
      HomotopyCategory.homMk e.toTruncated ≫
          HomotopyCategory.homMk (s.map (fibre p t).ι).toTruncated =
        HomotopyCategory.homMk e'.toTruncated := by
  have := hp.1
  have := quasicategory_fibre p t
  obtain ⟨hb, s, hs, hse, hiso⟩ := he.exists_comparison he' h
  have key : ∀ {a b : (nerve D) _⦋0⦌} (f : Edge a b) (hab : b = a),
      nerve.homEquiv f = eqToHom (congrArg nerveEquiv hab.symm) → f.edge = (nerve D).σ 0 a := by
    rintro a b f rfl hf
    rw [show f = Edge.id _ from nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id _).symm)]
    rfl
  obtain ⟨v, hv⟩ := exists_fibre_edge_of_app_eq (x := b) (y := c) s.edge s.src_eq s.tgt_eq
    ((key (s.map p) hb hs).trans
      (congrArg ((nerve D).σ 0) ((vertex_mem_fibre_iff p _ _).1 b.2)))
  obtain rfl : v.map (fibre p t).ι = s := Edge.ext hv
  refine ⟨v, ?_, hse⟩
  have hi := (SSet.isInvertibleEdge_iff_isIso_homMk (v.map (fibre p t).ι)).2 hiso
  exact (SSet.isInvertibleEdge_iff_isIso_homMk v).1 ((isInvertibleEdge_iff_edge v).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' v.edge) rfl
      (Straightening.isInvertibleEdge_fibre hp v.edge
        (isCoCartesianEdge_of_isInvertibleEdge hp.1 _ hi))))

variable {M : SSet.{u}} {q : M ⟶ NDelta.{u} 1}
  {T D : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
    (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
  {H K : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M}

/-- The face pairs given by transports along the two faces. -/
noncomputable def FacePair.ofTransports
    (hH : IsCoCartesianTransformation q (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge H)
    (H₀ : ι₀ ≫ H = (fibre q _).ι) (H₁ : ι₁ ≫ H = T ≫ (fibre q _).ι)
    (hK : IsCoCartesianTransformation q (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge K)
    (K₀ : ι₀ ≫ K = (fibre q _).ι) (K₁ : ι₁ ≫ K = D ≫ (fibre q _).ι)
    (y : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    FacePair q y (T.app _ y) (D.app _ y) where
  face₀ := MapEdge.component H H₀ H₁ y
  face₁ := MapEdge.component K K₀ K₁ y
  app_face₀ := (SSet.yonedaEquiv_comp _ _).symm.trans (by
    rw [Category.assoc, hH.1, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
  app_face₁ := (SSet.yonedaEquiv_comp _ _).symm.trans (by
    rw [Category.assoc, hK.1, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
  isCoCartesian_face₀ := hH.2 y
  isCoCartesian_face₁ := hK.2 y

/-- **The squares of an edge into a face pair.**  A face pair at `x` has equivalences from the
transports of `x`, and for an edge `w` into `x` the transports of `w` followed by them complete
the two squares. -/
theorem FacePair.exists_squares (hq : IsCoCartesianFibration q) [Quasicategory M]
    [Quasicategory (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})]
    (hH : IsCoCartesianTransformation q (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge H)
    (H₀ : ι₀ ≫ H = (fibre q _).ι) (H₁ : ι₁ ≫ H = T ≫ (fibre q _).ι)
    (hK : IsCoCartesianTransformation q (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge K)
    (K₀ : ι₀ ≫ K = (fibre q _).ι) (K₁ : ι₁ ≫ K = D ≫ (fibre q _).ι)
    {x : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌} (E : FacePair q x v₀ v₁) :
    ∃ (c₀ : Edge (T.app _ x) v₀) (c₁ : Edge (D.app _ x) v₁),
      IsIso (HomotopyCategory.homMk c₀.toTruncated) ∧
      IsIso (HomotopyCategory.homMk c₁.toTruncated) ∧
      ∀ y (w : Edge y x) (w₀ : Edge (T.app _ y) v₀) (w₁ : Edge (D.app _ y) v₁),
        HomotopyCategory.homMk w₀.toTruncated =
            HomotopyCategory.homMk (w.map T).toTruncated ≫
              HomotopyCategory.homMk c₀.toTruncated →
        HomotopyCategory.homMk w₁.toTruncated =
            HomotopyCategory.homMk (w.map D).toTruncated ≫
              HomotopyCategory.homMk c₁.toTruncated →
        (HomotopyCategory.homMk (ofTransports hH H₀ H₁ hK K₀ K₁ y).face₀.toTruncated ≫
            HomotopyCategory.homMk (w₀.map (fibre q _).ι).toTruncated =
          HomotopyCategory.homMk (w.map (fibre q _).ι).toTruncated ≫
            HomotopyCategory.homMk E.face₀.toTruncated) ∧
        (HomotopyCategory.homMk (ofTransports hH H₀ H₁ hK K₀ K₁ y).face₁.toTruncated ≫
            HomotopyCategory.homMk (w₁.map (fibre q _).ι).toTruncated =
          HomotopyCategory.homMk (w.map (fibre q _).ι).toTruncated ≫
            HomotopyCategory.homMk E.face₁.toTruncated) := by
  let E' := ofTransports hH H₀ H₁ hK K₀ K₁ x
  obtain ⟨c₀, hc₀, e₀⟩ := IsCoCartesianEdge.exists_fibre_comparison hq E'.isCoCartesian_face₀
    E.isCoCartesian_face₀ (E'.app_face₀.trans E.app_face₀.symm)
  obtain ⟨c₁, hc₁, e₁⟩ := IsCoCartesianEdge.exists_fibre_comparison hq E'.isCoCartesian_face₁
    E.isCoCartesian_face₁ (E'.app_face₁.trans E.app_face₁.symm)
  refine ⟨c₀, c₁, hc₀, hc₁, fun y w w₀ w₁ h₀ h₁ => ?_⟩
  let Φ := SSet.Truncated.mapHomotopyCategory ((truncation 2).map
    (fibre q (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)).ι)
  have k₀ := congrArg Φ.map h₀
  have k₁ := congrArg Φ.map h₁
  rw [Functor.map_comp] at k₀ k₁
  constructor
  · refine (congrArg (_ ≫ ·) k₀).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (homMk_component_square H H₀ H₁ w)).trans
      ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) e₀
  · refine (congrArg (_ ≫ ·) k₁).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (homMk_component_square K K₀ K₁ w)).trans
      ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) e₁

end InfinityCat
