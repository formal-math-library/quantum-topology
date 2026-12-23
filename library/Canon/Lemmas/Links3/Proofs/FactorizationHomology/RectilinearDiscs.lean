import Canon.Lemmas.Links3.Proofs.FactorizationHomology.FramedDiscFamilies
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RectilinearFamily
import Canon.Published3.FactorizationHomology.RectilinearDiscs

/-!
# Rectilinear embeddings of discs as framed embeddings

The proofs turn families of rectilinear embeddings of discs into families of framed embeddings. On
spaces of morphisms this is the official functor from the category of operators of the little discs
operad to families of framed manifolds.

## Main results

* `Published3.Links.RectilinearDiscs.ofRectilinear_agree`: the framed embeddings that belong to a
  family of rectilinear embeddings.
* `Published3.Links.RectilinearDiscs.ofRectilinearMap_agree`: the map of simplicial sets.
-/

noncomputable section

namespace Published3.Links.RectilinearDiscs

open CategoryTheory
open Canon (SegalGamma TopologicalSimplex)
open FactorizationHomology (BallMap Emb1 FrFam FramedManifold Inf Piece)

variable {n l : ℕ} {X Y : SegalGamma}

/-- The identity of two framed manifolds with the same points and framings. -/
def idEmb {P Q : FramedManifold n} (h : P.graph = Q.graph) :
    Emb1 (Sum.inr P : Piece n) (Sum.inr Q) :=
  Emb1.incl _ _ h.subset (IsHomeomorph.isOpenEmbedding (isHomeomorph_iff_exists_inverse.2
    ⟨continuous_inclusion _, Set.inclusion (Emb1.support_mono h.superset), fun _ => rfl,
      fun _ => rfl, continuous_inclusion _⟩))

/-- Families of copies of two framed manifolds with the same points and framings. -/
def familyIso {P Q : FramedManifold n} (h : P.graph = Q.graph) (k : ℕ) :
    (FrFam.of fun _ : Fin k => Sum.inr P : FrFam.{0} n) ≅ FrFam.of fun _ : Fin k => Sum.inr Q where
  hom := ⟨fun j => Sum.inr ⟨j, idEmb h⟩, fun _ _ _ _ _ hne h h' => absurd
    ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm) hne⟩
  inv := ⟨fun j => Sum.inr ⟨j, idEmb h.symm⟩, fun _ _ _ _ _ hne h h' => absurd
    ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm) hne⟩
  hom_inv_id := Subtype.ext (funext fun j => congrArg Sum.inr (congrArg (Sigma.mk j)
    (Emb1.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => one_mul 1))))
  inv_hom_id := Subtype.ext (funext fun j => congrArg Sum.inr (congrArg (Sigma.mk j)
    (Emb1.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => one_mul 1))))

/-- The official unit disc and the ball of the proofs have the same points and framings. -/
theorem graph_openDisc (n : ℕ) : (openDisc n).graph = (FramedManifold.ball n).graph :=
  Set.ext fun _ => and_congr Iff.rfl mem_ball_zero_iff.symm

/-- The identity keeps the framings. -/
theorem idEmb_path {P Q : FramedManifold n} (h : P.graph = Q.graph) (p : P.support) (t) :
    (idEmb h).path (p, t) = 1 :=
  rfl

section Disc

variable (ρ : BallMap n) {a b : UnitDisc n} (d : a ⟶ b) (p : (openDisc n).support)
  (t : unitInterval)

/-- The points of the embedding of the proofs. -/
theorem coe_map_ballAffine_comp :
    ((((Emb1.ballAffine ρ).comp (idEmb (graph_openDisc n))).map p :
      (FramedManifold.ball n).support) : Inf n) = (0, ρ.1.1.ofLp + ρ.1.2 • p.1.2) :=
  rfl

/-- The points of the official embedding. -/
theorem coe_map_comp_framedRectilinear :
    ((((idEmb (graph_openDisc n)).comp (framedRectilinear d)).map p :
      (FramedManifold.ball n).support) : Inf n) = (0, d.radius • p.1.2 + d.centre.ofLp) :=
  rfl

/-- The homotopy of framings of the embedding of the proofs. -/
theorem path_ballAffine_comp :
    ((Emb1.ballAffine ρ).comp (idEmb (graph_openDisc n))).path (p, t) =
      FactorizationHomology.scalarPower ρ.1.2 ρ.2.1 t := by
  refine (Emb1.comp_path_apply (P := Sum.inr (openDisc n)) _ _ p t).trans ?_
  rw [idEmb_path, mul_one, Emb1.ballAffine_path_apply]

/-- The homotopy of framings of the official embedding. -/
theorem path_comp_framedRectilinear :
    ((idEmb (graph_openDisc n)).comp (framedRectilinear d)).path (p, t) =
      scalarPower n d.radius_pos t := by
  refine (Emb1.comp_path_apply (P := Sum.inr (openDisc n)) _ _ p t).trans ?_
  rw [idEmb_path, one_mul]
  rfl

/-- The two framed embeddings of a rectilinear embedding of a disc in a disc agree. -/
theorem ballAffine_comp_idEmb (h : ρ.1 = (d.centre, d.radius)) :
    (Emb1.ballAffine ρ).comp (idEmb (graph_openDisc n)) =
      (idEmb (graph_openDisc n)).comp (framedRectilinear d) := by
  refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext ?_) (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
  · refine (coe_map_ballAffine_comp ρ p).trans (.trans ?_ (coe_map_comp_framedRectilinear d p).symm)
    rw [h, add_comm]
  · refine (path_ballAffine_comp ρ p t).trans (.trans ?_ (path_comp_framedRectilinear d p t).symm)
    refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
    rw [FactorizationHomology.scalarPower_apply, scalarPower_apply, h]

end Disc

/-- The discs of a finite pointed set in the two categories. -/
def discsIso (n : ℕ) (X : SegalGamma) : discFamily.{0} n X.card ≅ SegalGamma.balls n X :=
  familyIso (graph_openDisc n) X.card

/-- **Rectilinear embeddings as framed embeddings.** The framed embeddings that the proofs attach to
a family of rectilinear embeddings are those that the official functor attaches to it. -/
theorem ofRectilinear_agree (f : Canon.RectilinearFamily n X Y l) (s : TopologicalSimplex l) :
    (discsIso n X).hom ≫ FramedDiscFamilies.familyHom (Canon.BallDiscs.ofRectilinear f) s =
      (rectilinearToFramed n).map (RectilinearFamily.rectilinearEquiv f s) ≫
        (discsIso n Y).hom := by
  have h : FramedDiscFamilies.familyHom (Canon.BallDiscs.ofRectilinear f) s = f.toBalls s :=
    (f.toBalls_eq s).symm
  rw [h]
  refine Subtype.ext (funext fun i => ?_)
  rcases hi : f.map.toFun i with _ | j
  · have hL : (f.toBalls s).1 i = Sum.inl PUnit.unit := by
      change FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) (f.map.toFun i) _ = _
      rw [hi]
      rfl
    have hR : (RectilinearFamily.rectilinearEquiv f s).1 i = Sum.inl PUnit.unit := by
      change (f.map.toFun i).elim _ _ = _
      rw [hi]
      rfl
    refine (FrFam.Slot.comp_inr_inl (Y := SegalGamma.balls n X) (f.toBalls s).1 i _ hL).trans ?_
    exact (congrArg (fun c => FrFam.Slot.comp (discsIso n Y).hom.1 (framedSlot c)) hR).symm
  · have hL : (f.toBalls s).1 i = Sum.inr ⟨j, Emb1.ballAffine (f.ballMap i j hi s)⟩ := by
      change FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) (f.map.toFun i) _ = _
      rw [hi]
      exact FrFam.Slot.ofOption_some_of_eq_some (f.ballEmb_eq i s j hi)
    have hR : (RectilinearFamily.rectilinearEquiv f s).1 i =
        Sum.inr ⟨j, RectilinearFamily.disc f i s⟩ := by
      change (f.map.toFun i).elim _ _ = _
      rw [hi]
      rfl
    refine (FrFam.Slot.comp_inr_inr (Y := SegalGamma.balls n X) (f.toBalls s).1 i _ hL).trans ?_
    refine Eq.trans ?_
      (congrArg (fun c => FrFam.Slot.comp (discsIso n Y).hom.1 (framedSlot c)) hR).symm
    exact congrArg (fun e => (Sum.inr ⟨j, e⟩ :
      FrFam.Slot (Sum.inr (openDisc n)) (SegalGamma.balls n Y)))
        (ballAffine_comp_idEmb (a := PUnit.unit) (b := PUnit.unit) (f.ballMap i j hi s)
          (RectilinearFamily.disc f i s) rfl)

/-- **The map of simplicial sets** from rectilinear to framed embeddings of the proofs is given by
the official functor on the spaces of morphisms. -/
theorem ofRectilinearMap_agree (P : (X ⟶ Y) → Prop) (K)
    (f : (Canon.BallDiscs.rectilinearSpace n X Y P).obj K) (s) :
    (TopCat.toSSetObjEquiv _ K ((FramedDiscFamilies.familyToHom n P).app K
      ((Canon.BallDiscs.ofRectilinearMap n X Y P).app K f)) s).1 =
        (discsIso n X).inv ≫
          (rectilinearToFramed n).map (RectilinearFamily.rectilinearEquiv f.1 s) ≫
            (discsIso n Y).hom :=
  (Iso.eq_inv_comp _).2 (ofRectilinear_agree f.1 s)

end Published3.Links.RectilinearDiscs

end
