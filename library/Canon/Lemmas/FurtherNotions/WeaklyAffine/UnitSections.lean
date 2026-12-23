import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.FurtherNotions.WeaklyAffine.FullAt
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnitOfAdjunction

/-!
# Units and the right adjoint of a symmetric monoidal functor

Let `F : C ⟶ D` be a symmetric monoidal functor with right adjoint `G` that is full on maps to the
unit.  Then `G` sends the unit of `D` to that of `C`.  If `D` consists of the modules over this
algebra, then the unit of `D` is compact when that of `C` is.

## Main results

* `FurtherNotions.isCoCartesianEdge_map_rightAdjoint`: the right adjoint sends the unit to the unit.
* `FurtherNotions.isCardinalCompact_of_sections`: the unit is compact.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.Operators
open InfinityCat.SegalFibration (mapHo)

namespace FurtherNotions

/-- An isomorphism between sets with one point is the identity. -/
theorem eq_eqToHom_of_isIso {X Y : FinPtd.{u}} (hX : X = FinPtd.of 1) (hY : Y = FinPtd.of 1)
    (f : X ⟶ Y) [IsIso f] : f = eqToHom (hX.trans hY.symm) := by
  subst hX hY
  refine funext fun i => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) i (0 : Fin 1)
  rcases h : f (0 : Fin 1) with _ | j
  · have h₀ := congrFun (IsIso.hom_inv_id f) (0 : Fin 1)
    change (f (0 : Fin 1)).bind _ = some (0 : Fin 1) at h₀
    rw [h] at h₀
    exact nomatch h₀
  · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

section

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F) {G : D.total ⟶ C.total} (hG : IsLeftAdjoint F G)

include hG

/-- **The right adjoint sends the unit to the unit** if the functor is full on maps to the unit. -/
theorem isCoCartesianEdge_map_rightAdjoint {s : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hs : IsUnitVertex C.proj s.1) {o₀ o₁ : D.total _⦋0⦌} (u : Edge o₀ o₁)
    (hu : IsCoCartesianEdge D.proj u.edge) (h₀ : D.proj.app _ o₀ = NFin.pt 0)
    (h₁ : D.proj.app _ o₁ = NFin.pt 1) (hG₀ : C.proj.app _ (G.app _ o₀) = NFin.pt 0)
    (hG₁ : C.proj.app _ (G.app _ o₁) = NFin.pt 1)
    (hFs : IsFullAt (mapHo (underlyingMap F hF.1)) (hoObj s)) :
    IsCoCartesianEdge C.proj (u.map G).edge := by
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk F :
      (⟨C.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨D.total, inferInstance⟩))
    (G := ObjectProperty.homMk G) hG
  let a := adj.homotopyCategoryAdjunction
  obtain ⟨e, he, hc, h0⟩ := hs
  let e' : Edge (C.total.δ 1 e) s.1 := Edge.mk e rfl h0
  have hw : C.total.δ 1 e ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    exact (SSet.δ_naturality_apply C.proj 1 e).trans ((congrArg _ he).trans (NFin.fold 0).src_eq)
  let V : (underlying C.proj : SSet.{u}) _⦋0⦌ := ⟨G.app _ o₁, (vertex_mem_fibre_iff _ _ _).2 hG₁⟩
  have hi (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
      (homotopyIndex C.proj).obj (fibreObj C x) = FinPtd.of 1 := (mem_fibre_iff C x.1).1 x.2
  have hi' (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
      (homotopyIndex D.proj).obj (fibreObj D ((underlyingMap F hF.1).app _ x)) = FinPtd.of 1 :=
    (mem_fibre_iff D _).1 ((underlyingMap F hF.1).app _ x).2
  refine isCoCartesianEdge_of_isUniversalArrow (u.map G)
    (isUniversalArrow_map_rightAdjoint (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex D) (homotopyMap hF) a (e := edgeClass C e')
      (isUniversalArrow_edgeClass C hc) ((mem_fibre_iff C _).1 hw) (hi s) (u := edgeClass D u)
      (isUniversalArrow_edgeClass D hu)
      ((mem_fibre_iff D _).1 ((vertex_mem_fibre_iff _ _ _).2 h₀))
      ((mem_fibre_iff D _).1 ((vertex_mem_fibre_iff _ _ _).2 h₁))
      ((mem_fibre_iff C _).1 ((vertex_mem_fibre_iff _ _ _).2 hG₀))
      ((mem_fibre_iff C _).1 ((vertex_mem_fibre_iff _ _ _).2 hG₁)) (fun g hg => ?_) fun h hh => ?_)
  · obtain ⟨g, rfl⟩ := Operators.exists_fibre_edge (x := (underlyingMap F hF.1).app _ V)
      (y := (underlyingMap F hF.1).app _ s) g
      (@eq_eqToHom_of_isIso _ _ (hi' V) (hi' s) _ hg)
    obtain ⟨f, hf⟩ := hFs.1 (hoObj V) (Truncated.HomotopyCategory.homMk g.toTruncated)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    exact ⟨fibreClass C f, edgeClass_fibre_congr D hf⟩
  · have hh' : IsIso ((homotopyIndex C.proj).map h) := by
      rw [Functor.congr_hom (homotopyMap hF).over_eq.symm h, Functor.comp_map, hh,
        CategoryTheory.Functor.map_id]
      infer_instance
    obtain ⟨h, rfl⟩ := Operators.exists_fibre_edge (x := s) (y := s) h
      (@eq_eqToHom_of_isIso _ _ (hi s) (hi s) _ hh')
    have hid : fibreClass D (Edge.id ((underlyingMap F hF.1).app _ s)) = 𝟙 _ :=
      Truncated.HomotopyCategory.homMk_id _
    have h' := hFs.2 (Truncated.HomotopyCategory.homMk h.toTruncated)
      ((homMk_fibre_eq (e := h.map (underlyingMap F hF.1)) (hh.trans hid.symm)).trans
        (Truncated.HomotopyCategory.homMk_id _))
    exact (edgeClass_fibre_congr C (h'.trans (Truncated.HomotopyCategory.homMk_id _).symm)).trans
      (Truncated.HomotopyCategory.homMk_id _)

/-- So the image of the unit as an algebra is the trivial algebra. -/
theorem isCoCartesianEdge_sections {M : SymmetricMonoidalInfinityCategory.{u}}
    {E : C.total ⟶ M.total} (hE : IsSymMonFunctor C.proj M.proj E)
    {s : (underlying C.proj : SSet.{u}) _⦋0⦌} (hs : IsUnitVertex C.proj s.1)
    {𝒪 : (commutativeAlgebras D.proj) _⦋0⦌}
    (h𝒪 : ∀ e, IsCoCartesianEdge D.proj ((algebraSection D.proj 𝒪).app _ e))
    {A : (commutativeAlgebras M.proj) _⦋0⦌}
    (hA : algebraSection D.proj 𝒪 ≫ G ≫ E = algebraSection M.proj A)
    (hFs : IsFullAt (mapHo (underlyingMap F hF.1)) (hoObj s)) :
    IsCoCartesianEdge M.proj ((algebraSection M.proj A).app _ (NFin.fold 0).edge) := by
  have hO (n) : D.proj.app _ ((algebraSection _ 𝒪).app _ (NFin.pt n)) = NFin.pt n :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (isOperadMap_algebraSection _ 𝒪).1 (op ⦋0⦌)) _
  have hG' (n) : C.proj.app _ (G.app _ ((algebraSection _ 𝒪).app _ (NFin.pt n))) = NFin.pt n := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hE.1 (op ⦋0⦌))
      (G.app _ ((algebraSection _ 𝒪).app _ (NFin.pt n)))
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋0⦌)) (NFin.pt n)
    have h₃ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (isOperadMap_algebraSection _ A).1 (op ⦋0⦌)) (NFin.pt n)
    exact h₁.symm.trans ((congrArg (M.proj.app _) h₂).trans h₃)
  have key := isCoCartesianEdge_map_rightAdjoint hF hG hs
    ((NFin.fold 0).map (algebraSection D.proj 𝒪)) (h𝒪 _) (hO 0) (hO 1) (hG' 0) (hG' 1) hFs
  exact (congrArg (IsCoCartesianEdge M.proj) (ConcreteCategory.congr_hom
    (NatTrans.congr_app hA (op ⦋1⦌)) (NFin.fold 0).edge)).mp
      (hE.2 (G.app _ ((algebraSection D.proj 𝒪).app _ (NFin.fold 0).edge)) key)

end

/-- **The unit is compact** if `G` moreover gives an equivalence to the modules over this algebra,
and the unit of `M` is compact. -/
theorem isCardinalCompact_of_sections {M : SymmetricMonoidalInfinityCategory.{u + 1}}
    {C D : SymmetricMonoidalInfinityCategory.{u + 1}} {F : C.total ⟶ D.total}
    (hF : IsSymMonFunctor C.proj D.proj F) {G : D.total ⟶ C.total} (hG : IsLeftAdjoint F G)
    {E : C.total ⟶ M.total} (hE : IsSymMonFunctor C.proj M.proj E)
    {s : (underlying C.proj : SSet.{u + 1}) _⦋0⦌} (hs : IsUnitVertex C.proj s.1)
    {𝒪 : (commutativeAlgebras D.proj) _⦋0⦌}
    (h𝒪 : ∀ e, IsCoCartesianEdge D.proj ((algebraSection D.proj 𝒪).app _ e))
    {A : (commutativeAlgebras M.proj) _⦋0⦌}
    (hA : algebraSection D.proj 𝒪 ≫ G ≫ E = algebraSection M.proj A)
    {Φ : (underlying D.proj : SSet.{u + 1}) ⟶ underlying (commutativeModulesOver.proj M.proj A)}
    (hΦ : IsEquivalence Φ)
    (hι : Φ ≫ moduleForget M.proj A ≫ (underlying M.proj).ι = (underlying D.proj).ι ≫ G ≫ E)
    (hFs : IsFullAt (mapHo (underlyingMap F hF.1)) (hoObj s))
    {m : (underlying M.proj : SSet.{u + 1}) _⦋0⦌} (hm : M.IsUnitObject m)
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0 m)
    {o : (underlying D.proj : SSet.{u + 1}) _⦋0⦌} (ho : D.IsUnitObject o) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 o := by
  have hu := isCoCartesianEdge_sections hF hG hE hs h𝒪 hA hFs
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  have := M.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre D.proj _
  have : Quasicategory (underlying M.proj : SSet.{u + 1}) := quasicategory_fibre M.proj _
  have := hΦ.2.1
  have hf := hΦ.comp (isEquivalence_of_trivialFibration (moduleForget M.proj A) fun _ =>
    trivialFibrations_moduleForget hu _ (.infer_property _))
  have unit {N : SymmetricMonoidalInfinityCategory.{u + 1}} (B : (commutativeAlgebras N.proj) _⦋0⦌)
      (h : IsCoCartesianEdge N.proj ((algebraSection N.proj B).app _ (NFin.fold 0).edge)) :
      IsUnitVertex N.proj ((algebraSection N.proj B).app _ (NFin.pt 1)) :=
    ⟨_, ConcreteCategory.congr_hom
      (NatTrans.congr_app (isOperadMap_algebraSection _ B).1 (op ⦋1⦌)) _, h,
        ((NFin.fold 0).map (algebraSection N.proj B)).tgt_eq⟩
  let o₁ : (underlying D.proj : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(algebraSection D.proj 𝒪).app _ (NFin.pt 1), (vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app (isOperadMap_algebraSection _ 𝒪).1 _) _)⟩
  have h₁ : D.IsUnitObject o₁ := IsUnitVertex.isUnitObject D.isSymmetricMonoidal (unit 𝒪 (h𝒪 _))
  have h₂ : M.IsUnitObject ((Φ ≫ moduleForget M.proj A).app _ o₁) := by
    refine IsUnitVertex.isUnitObject M.isSymmetricMonoidal ((congrArg (IsUnitVertex M.proj) ?_).mpr
      (unit A hu))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) o₁).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋0⦌)) (NFin.pt 1))
  exact isCardinalCompact_of_isUnitObject_of_isUnitObject h₁ ho ((hf.isCardinalCompact_iff _ _).1
    (isCardinalCompact_of_isUnitObject_of_isUnitObject hm h₂ hc))

end FurtherNotions
