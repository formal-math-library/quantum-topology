/-
Wedges of Moore spectra as formal suspensions of wedges of Moore spaces.
-/
import Canon.Lemmas.Checks.ClassifyingSpace.BasedEquivalence
import Canon.Lemmas.Checks.ClassifyingSpace.CofibredPoint
import Canon.Lemmas.Topology.FormalSuspension
import Canon.Lemmas.Topology.MooreSuspension
import Canon.Lemmas.Topology.SuspensionHomotopy
import Canon.FurtherTheorems.MooreWedge

/-!
# Wedges of Moore spectra and wedges of Moore spaces

A wedge of Moore spectra has summands of different degrees.  After two suspensions each summand is a
Moore space: its base point can be moved to a vertex, and reduced suspension at a vertex shifts the
homology and keeps a CW structure.  As suspension commutes with wedges, a wedge of Moore spectra is
a formal suspension of a wedge of Moore spaces.

## Main results

* `PointedTopCat.nonempty_basedHomotopyEquiv_of_isColimit`: wedges of pointed homotopy equivalences.
* `FurtherTheorems.MooreWedge.isWedgeOfMooreSpectra_iff_exists_isMooreSpace`: **one degree for all
  summands.**
-/

open CategoryTheory ContinuousMap Limits Set Topology unitInterval

universe u

namespace PointedTopCat

variable {J : Type u} {X Y : J → PointedTopCat.{u}}

/-- Two maps from a wedge are homotopic relative to the base point if they are so on every
summand. -/
theorem homotopic_of_isColimit {c : Cofan X} (hc : IsColimit c) {Z : PointedTopCat.{u}}
    {f g : c.pt ⟶ Z} (h : ∀ j, homotopic (c.inj j ≫ f) (c.inj j ≫ g)) : homotopic f g := by
  let H (j : J) := (h j).some
  let P : PointedTopCat.{u} := of C(I, Z.right) (.const I Z.pt)
  let K (j : J) : X j ⟶ P := Under.homMk
    (TopCat.ofHom ((H j).toContinuousMap.comp prodSwap).curry)
    (by ext ⟨⟩; exact ContinuousMap.ext fun t => (H j).prop' t rfl)
  let L : c.pt ⟶ P := Cofan.IsColimit.desc hc K
  let E (t : I) : P ⟶ Z := Under.homMk (TopCat.ofHom ⟨fun γ => γ t, by fun_prop⟩) (by ext ⟨⟩; rfl)
  have hE (t : I) (j : J) : c.inj j ≫ L ≫ E t = K j ≫ E t := by
    rw [← Category.assoc, Cofan.IsColimit.fac]
  have h0 : L ≫ E 0 = f := Cofan.IsColimit.hom_ext hc _ _ fun j => (hE 0 j).trans <| by
    ext x
    exact (H j).apply_zero x
  have h1 : L ≫ E 1 = g := Cofan.IsColimit.hom_ext hc _ _ fun j => (hE 1 j).trans <| by
    ext x
    exact (H j).apply_one x
  refine homotopicOfPairs_of_map
    ⟨fun p => (show C(I, Z.right) from L.right.hom p.2) p.1, ?_⟩ (fun x => ?_) (fun x => ?_) ?_
  · have := L.right.hom.continuous
    fun_prop
  · exact congrArg (fun k => k.right.hom x) h0
  · exact congrArg (fun k => k.right.hom x) h1
  · rintro t _ rfl
    exact (congrArg (fun γ : C(I, Z.right) => γ t) (hom_pt L))

/-- **A wedge of pointed homotopy equivalences** is a pointed homotopy equivalence. -/
theorem nonempty_basedHomotopyEquiv_of_isColimit {c : Cofan X} (hc : IsColimit c) {d : Cofan Y}
    (hd : IsColimit d) (h : ∀ j, Nonempty (BasedHomotopyEquiv (X j).pt (Y j).pt)) :
    Nonempty (BasedHomotopyEquiv c.pt.pt d.pt.pt) := by
  let e (j : J) := (h j).some
  let f (j : J) : X j ⟶ Y j :=
    Under.homMk (TopCat.ofHom (e j).toFun.1) (by ext ⟨⟩; exact (e j).toFun.2)
  let g (j : J) : Y j ⟶ X j :=
    Under.homMk (TopCat.ofHom (e j).invFun.1) (by ext ⟨⟩; exact (e j).invFun.2)
  let F : c.pt ⟶ d.pt := Cofan.IsColimit.desc hc fun j => f j ≫ d.inj j
  let G : d.pt ⟶ c.pt := Cofan.IsColimit.desc hd fun j => g j ≫ c.inj j
  have hFG : homotopic (F ≫ G) (𝟙 _) := homotopic_of_isColimit hc fun j => by
    have h1 : c.inj j ≫ F ≫ G = (f j ≫ g j) ≫ c.inj j := by
      rw [← Category.assoc, Cofan.IsColimit.fac, Category.assoc, Cofan.IsColimit.fac,
        Category.assoc]
    rw [h1, Category.comp_id]
    exact homotopicOfPairs_comp_left (c.inj j).right.hom (by rintro _ rfl; exact hom_pt _)
      (e j).left_inv
  have hGF : homotopic (G ≫ F) (𝟙 _) := homotopic_of_isColimit hd fun j => by
    have h1 : d.inj j ≫ G ≫ F = (g j ≫ f j) ≫ d.inj j := by
      rw [← Category.assoc, Cofan.IsColimit.fac, Category.assoc, Cofan.IsColimit.fac,
        Category.assoc]
    rw [h1, Category.comp_id]
    exact homotopicOfPairs_comp_left (d.inj j).right.hom (by rintro _ rfl; exact hom_pt _)
      (e j).right_inv
  exact ⟨⟨⟨F.right.hom, hom_pt F⟩, ⟨G.right.hom, hom_pt G⟩, hFG, hGF⟩⟩

end PointedTopCat

namespace Topology

open RelCWComplex

/-- Points of a CW complex are joined to vertices. -/
theorem CWComplex.exists_joined_vertex {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (x : X) :
    ∃ v ∈ (skeleton (univ : Set X) 0 : Set X), Joined x v := by
  have key (n : ℕ) : ∀ (i : cell (univ : Set X) n), ∀ x ∈ closedCell n i,
      ∃ v ∈ (skeleton (univ : Set X) 0 : Set X), Joined x v := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i x hx
      obtain _ | n := n
      · exact ⟨x, closedCell_subset_skeleton 0 i hx, .refl x⟩
      · obtain ⟨y, hy⟩ := nonempty_cellFrontier n.succ_ne_zero i
        obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeleton_iff.1 (cellFrontier_subset_skeleton n i hy)
        obtain ⟨v, hv, hyv⟩ := ih m (Nat.lt_succ_of_le (by exact_mod_cast hm)) j y
          (openCell_subset_closedCell m j hj)
        have hc : IsPathConnected (closedCell (n + 1) i) :=
          ((convex_closedBall 0 1).isPathConnected ⟨0, by simp⟩).image' (continuousOn _ i)
        exact ⟨v, hv, (hc.joinedIn x hx y (cellFrontier_subset_closedCell _ i hy)).joined.trans hyv⟩
  have hx : x ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), closedCell n i := by
    rw [CWComplex.union]
    exact mem_univ x
  obtain ⟨n, i, hi⟩ := by simpa only [mem_iUnion] using hx
  exact key n i x hi

end Topology

namespace FurtherTheorems.MooreWedge

/-- The base point of a CW complex can be moved along a path. -/
theorem nonempty_basedHomotopyEquiv_of_joined {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {x v : X} (h : Joined x v) : Nonempty (BasedHomotopyEquiv x v) := by
  have hc := Checks.ClassifyingSpace.cofibred_singleton (X := X)
  obtain ⟨F, h0, hF⟩ := Checks.ClassifyingSpace.exists_homotopic_apply_eq (hc x) (.id X) h.somePath
  let f : C(X, X) := ⟨fun x => F (x, 1), by fun_prop⟩
  have hf : f.Homotopic (.id X) :=
    (Checks.ClassifyingSpace.homotopic_of_cylinder F h0 fun _ => rfl).symm
  obtain ⟨e, -⟩ := Checks.ClassifyingSpace.exists_basedHomotopyEquiv_of_map (hc x) (hc v) f
    ((hF 1).trans h.somePath.target) (.id X) hf hf
  exact ⟨e⟩

/-- The reduced suspensions at a vertex of a CW complex with reduced homology in one degree are CW
complexes with reduced homology in one degree, and their base points are vertices. -/
theorem exists_cwSpace_iteratedSuspension {X : PointedTopCat.{0}} [i : CWSpace X.right]
    (hX : X.pt ∈ (RelCWComplex.skeleton (univ : Set X.right) 0 : Set X.right)) {G : Type}
    [AddCommGroup G] {m : ℕ} (hG : Nonempty (TopCat.reducedSingularHomology ℤ X.right m ≃+ G))
    (h : ∀ k, k ≠ m → Subsingleton (TopCat.reducedSingularHomology ℤ X.right k)) (n : ℕ) :
    let Y := (PointedTopCat.iteratedSuspension n).obj X
    ∃ _ : CWSpace Y.right, Y.pt ∈ (RelCWComplex.skeleton (univ : Set Y.right) 0 : Set Y.right) ∧
      Nonempty (TopCat.reducedSingularHomology ℤ Y.right (m + n) ≃+ G) ∧
        ∀ k, k ≠ m + n → Subsingleton (TopCat.reducedSingularHomology ℤ Y.right k) := by
  induction n with
  | zero => exact ⟨i, hX, hG, h⟩
  | succ n ih =>
    obtain ⟨_, hY, hG, h⟩ := ih
    let Y := (PointedTopCat.iteratedSuspension n).obj X
    obtain ⟨i, hY'⟩ := PointedTopCat.exists_cwSpace_suspension hY
    have hw : Y.IsWellPointed := ⟨isClosed_singleton, CWComplex.exists_deformation_to_point Y.pt⟩
    have e := hw.nonempty_reducedSingularHomology_suspension_linearEquiv ℤ
    refine ⟨i, hY', ⟨(e _).some.toAddEquiv.trans hG.some⟩, fun k hk => ?_⟩
    obtain _ | k := k
    · have := PointedTopCat.pathConnectedSpace_right_suspension Y
      exact TopCat.subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ
        (PointedTopCat.suspension.obj Y).right
    · have := h k fun h => hk (congrArg (· + 1) h)
      exact (e k).some.toEquiv.subsingleton

/-- After two more suspensions the iterated suspensions of a Moore space, with any base point, are
homotopy equivalent to Moore spaces. -/
theorem exists_isMooreSpace {X : PointedTopCat.{0}} {G : Type} [AddCommGroup G] {m : ℕ}
    (h : IsMooreSpace G m X.right) (n : ℕ) : ∃ Y : PointedTopCat.{0},
      (∃ m', IsMooreSpace G m' Y.right) ∧ Nonempty (BasedHomotopyEquiv
        ((PointedTopCat.iteratedSuspension 2).obj ((PointedTopCat.iteratedSuspension n).obj X)).pt
          Y.pt) := by
  obtain ⟨-, _, ⟨_⟩, hG, h, -⟩ := h
  let i : CWSpace X.right := {}
  obtain ⟨v, hv, hxv⟩ := CWComplex.exists_joined_vertex X.pt
  let V : PointedTopCat.{0} := .of X.right v
  obtain ⟨_, hY, hG, h⟩ := exists_cwSpace_iteratedSuspension (X := V) (i := i) hv hG h n
  have e := nonempty_basedHomotopyEquiv_of_joined hxv
  exact ⟨_, ⟨_, isMooreSpace_iteratedSuspension_two hY hG h⟩,
    PointedTopCat.nonempty_basedHomotopyEquiv_iteratedSuspension
      (PointedTopCat.nonempty_basedHomotopyEquiv_iteratedSuspension (X := X) (Y := V) e n) 2⟩

/-- **One degree for all summands.**  A formal suspension `W` is a wedge of Moore spectra exactly if
it is stably homotopy equivalent to a formal suspension of a wedge of Moore spaces. -/
theorem isWedgeOfMooreSpectra_iff_exists_isMooreSpace {W : FormalSuspension.{0}} :
    IsWedgeOfMooreSpectra W ↔ ∃ (ι : Type) (M : ι → PointedTopCat.{0}) (c : Cofan M)
      (_ : IsColimit c) (d : ℤ), (∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ),
        IsMooreSpace G n (M a).right) ∧ W.StablyEquivalent ⟨c.pt, d⟩ := by
  constructor
  · rintro ⟨J, M, n, d, hM, hW⟩
    choose G _ m hM using hM
    choose Y hY hYM using fun j => exists_isMooreSpace (hM j) (n j)
    let X (j : J) := (PointedTopCat.iteratedSuspension (n j)).obj (M j)
    have := (PointedTopCat.iteratedSuspensionLoopAdjunction.{0} 2).leftAdjoint_preservesColimits
    have hX := isColimitCofanMkObjOfIsColimit (PointedTopCat.iteratedSuspension.{0} 2) X _
      (coproductIsCoproduct X)
    have h2 := FormalSuspension.stablyEquivalent_iteratedSuspension (∐ X) 2 (d - 2)
    rw [Nat.cast_ofNat, sub_add_cancel] at h2
    exact ⟨J, Y, _, coproductIsCoproduct Y, d - 2, fun j => ⟨G j, inferInstance, hY j⟩,
      hW.trans (h2.symm.trans (FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
        (PointedTopCat.nonempty_basedHomotopyEquiv_of_isColimit hX (coproductIsCoproduct Y) hYM)))⟩
  · rintro ⟨J, M, c, hc, d, hM, hW⟩
    exact ⟨J, M, fun _ => 0, d, hM, hW.trans <|
      FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl <|
        PointedTopCat.nonempty_basedHomotopyEquiv_of_isColimit hc (coproductIsCoproduct _)
          fun j => nonempty_basedHomotopyEquiv_refl _⟩

end FurtherTheorems.MooreWedge
