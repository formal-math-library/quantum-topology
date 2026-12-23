import Canon.Lemmas.InfinityCat.CatElements.BoundaryCylinder
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# A quasicategory is equivalent to its diagrams on stages

Both ends of the invertible cylinders on stages are trivial fibrations: a boundary extends
backwards from its end by the invertibility of the homotopies, and forwards from its start by
the pairings of the chains of stages and the invertibility at the short stages.  So the families
that simplices give form an equivalence.

## Main results

* `SSet.NerveToggle.exists_cylinder_extension`: homotopies extend along paired chains.
* `InfinityCat.hasLiftingProperty_finish`, `InfinityCat.hasLiftingProperty_start`.
* `InfinityCat.isEquivalence_toStageDiagrams`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CoherentNerve

namespace SSet.NerveToggle

open InfinityCat

variable {U : Type u} [PartialOrder U] {Q R : Set U → Prop} (T : NerveToggle Q R)
  {hQ : ∀ ⦃A B : Set U⦄, A ⊆ B → Q B → Q A} {hR : ∀ ⦃A B : Set U⦄, A ⊆ B → R B → R A}
  {W : SSet.{u}} [Quasicategory W]

include T in
/-- A homotopy on the chains with the property `Q` extends to those with the property `R`, with
prescribed ends. -/
theorem exists_cylinder_extension (hle : chainsWith Q hQ ≤ chainsWith R hR)
    (G : (chainsWith Q hQ : SSet.{u}) ⊗ Δ[1] ⟶ W) (g₀ g₁ : (chainsWith R hR : SSet.{u}) ⟶ W)
    (h₀ : ι₀ ≫ G = Subcomplex.homOfLE hle ≫ g₀) (h₁ : ι₁ ≫ G = Subcomplex.homOfLE hle ≫ g₁) :
    ∃ H : (chainsWith R hR : SSet.{u}) ⊗ Δ[1] ⟶ W,
      Subcomplex.homOfLE hle ▷ Δ[1] ≫ H = G ∧ ι₀ ≫ H = g₀ ∧ ι₁ ≫ H = g₁ := by
  let toQ : ((base hQ hR : (chainsWith R hR : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (chainsWith Q hQ : SSet.{u}) :=
    Subcomplex.lift ((base hQ hR).ι ≫ (chainsWith R hR).ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds (base hQ hR) (toQ ▷ Δ[1] ≫ G) g₀ g₁
    (by rw [ι₀_comp_assoc, h₀]; rfl) (by rw [ι₁_comp_assoc, h₁]; rfl)
  obtain ⟨H, hH⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι' (base hQ hR)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (T.innerAnodyneExtensions hQ hR)) f
  have hH' : ∀ d q (hq : q ∈ ((base hQ hR).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d), H.app d q = f.app d ⟨q, hq⟩ :=
    fun d q hq => congrArg (fun φ => φ.app d ⟨q, hq⟩) hH
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (q : (chainsWith R hR : SSet.{u}).obj d) (i : Fin 2),
      (q, endSimplex d i) ∈ ((base hQ hR).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d q i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨H, ?_, ?_, ?_⟩
  · ext d ⟨x, t⟩
    have hmem : ((⟨x.1, hle d x.2⟩ : (chainsWith R hR : SSet.{u}).obj d), t) ∈
        ((base hQ hR).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)
    exact (hH' d _ hmem).trans (hfG d ⟨_, hmem⟩ x.2)
  · ext d q
    exact (hH' d _ (hends d q 0)).trans (hf₀ d _ rfl)
  · ext d q
    exact (hH' d _ (hends d q 1)).trans (hf₁ d _ rfl)

end SSet.NerveToggle

namespace InfinityCat

variable {X : SSet.{u}} {n : ℕ} {d : SimplexCategoryᵒᵖ}

/-- A family on the boundary and at the last vertex determines a family. -/
theorem StageDiagram.ext_boundary {D D' : StageDiagram X (op ⦋n⦌)}
    (h : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (show (stageDiagrams X).obj _ from D) =
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (show (stageDiagrams X).obj _ from D'))
    (hL : ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains (lastVertex.{u} n).as).obj d),
      (D.1 _).app d v = (D'.1 _).app d v) : D = D' :=
  StageDiagram.ext' fun d j v => by
    by_cases hj : j = (lastVertex.{u} n).as
    · subst hj
      exact hL d v
    · have hv := boundarySmall_of_ne_last v fun e => hj (ULift.ext _ _ e)
      have key : ∀ E : StageDiagram X (op ⦋n⦌),
          ((E.map (retraction v)).1 j).app d v = (E.1 j).app d v := fun E =>
        E.congr (StageChains.sigma_push_eq (idxMap (retraction v)) v (retraction_fix v))
      exact ((key D).symm.trans (congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ stageDiagrams X =>
        ((ψ.app _ (bdSimplex (retraction v) (not_surjective_retraction hv)) :
          StageDiagram X _).1 j).app d v) h)).trans (key D')

variable {m : ℕ}

/-- The starts of a proper or low chain at the last vertex lie in the boundary. -/
theorem startsMap_mem_boundary {x : (nerve (Stage (lastVertex.{u} n))).obj d}
    (hx : Stage.ProperOrLow (omittable (Fin.last n)) (Set.range x.obj)) :
    (startsMap n).app d x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d := by
  intro hs
  have hlast : ¬∀ i, (x.obj i).start.as < (lastVertex.{u} n).as := fun h => by
    obtain ⟨i, hi⟩ := hs (Fin.last n)
    exact (h i).ne (ULift.ext _ _ hi)
  rcases hx with (⟨c, -, hc⟩ | ⟨c, hc⟩) | hlow
  · obtain ⟨i, hi⟩ := hs c.down
    exact hc _ ⟨i, rfl⟩ ((ULift.ext _ _ hi : (x.obj i).start.as = c) ▸ (x.obj i).path.left)
  · exact hlast fun i => lt_of_le_of_lt ((x.obj i).path.left_le c (hc _ ⟨i, rfl⟩).2)
      (hc _ ⟨i, rfl⟩).1
  · exact hlast fun i => hlow _ ⟨i, rfl⟩

/-- The short chains over the boundary are proper or low. -/
theorem properOrLow_shortMap_boundary {y : (Δ[n] : SSet.{u}).obj d}
    (hy : y ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d) :
    Stage.ProperOrLow (omittable (Fin.last n)) (Set.range ((shortMap n).app d y).obj) := by
  obtain ⟨c, hc⟩ := not_forall.1 hy
  by_cases hcl : c = Fin.last n
  · refine Or.inr ?_
    rintro _ ⟨i, rfl⟩
    exact show (⟨stdSimplex.asOrderHom y i⟩ : Idx.{u} (op ⦋n⦌)) < ⟨Fin.last n⟩ from
      lt_of_le_of_ne (Fin.le_last _) fun e => hc ⟨i, (congrArg ULift.down e).trans hcl.symm⟩
  · refine Or.inl (Or.inl ⟨⟨c⟩, ⟨hcl, hcl⟩, ?_⟩)
    rintro _ ⟨i, rfl⟩ hmem
    rcases Stage.mem_short.1 hmem with e | e
    · exact hc ⟨i, (congrArg ULift.down e).symm⟩
    · exact hcl (congrArg ULift.down e)

/-- The starts of the short stages. -/
theorem shortMap_comp_startsMap (n : ℕ) : shortMap.{u} n ≫ startsMap n = 𝟙 _ := by
  ext d y
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

variable (X)

/-- The end of the invertible cylinders is a trivial fibration. -/
theorem hasLiftingProperty_finish [Quasicategory X] (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (stageCylinders.finish X) := by
  refine ⟨fun {U y'} sq => CommSq.HasLift.mk' ?_⟩
  refine Classical.choice ?_
  rcases n with _ | m
  · refine ⟨⟨y' ≫ stageCylinders.constant X, ?_, ?_⟩⟩
    · ext
    · rw [Category.assoc, stageCylinders.constant_finish, Category.comp_id]
  · let y : X.obj (op ⦋m + 1⦌) := SSet.yonedaEquiv y'
    have hy : ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm y = U ≫ stageCylinders.finish X := by
      rw [Equiv.symm_apply_apply]
      exact sq.w.symm
    let L := (lastVertex.{u} (m + 1)).as
    obtain ⟨G, hG, hG₁⟩ := exists_cylinder_extension (properChains.{u} (Fin.last (m + 1)))
      CylinderBoundary.mem_properChains_vertex (CylinderBoundary.properHom U)
      (((toStageDiagrams X).app _ y : StageDiagram X _).1 L)
      (by
        ext d x
        have hx : ¬Function.Surjective (idxMap.{u} (startOperator x.1)) := fun hs =>
          startsMap_mem_boundary (Or.inl x.2) fun i =>
            let ⟨a, ha⟩ := hs ⟨i⟩
            ⟨a.down, congrArg ULift.down ha⟩
        exact (CylinderBoundary.properHom_end U x hx).trans
          (congrArg (fun ψ : (∂Δ[m + 1] : SSet.{u}) ⟶ X =>
            ψ.app d (bdSimplex (startOperator x.1) hx)) hy).symm)
      (fun k b _ _ => by
        obtain ⟨I⟩ := CylinderBoundary.properHom_invertible U
          (⟨(StageChains L).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op b,
            CylinderBoundary.mem_properChains_vertex _⟩ :
            (properChains.{u} (Fin.last (m + 1)) : SSet.{u}) _⦋0⦌)
        exact ⟨I.ofEq rfl⟩)
    obtain ⟨z, hz, hzy, -⟩ := CylinderBoundary.exists_extension U y hy G hG fun d v =>
      congrArg (fun φ => φ.app d v) hG₁
    refine ⟨⟨SSet.yonedaEquiv.symm (show (stageCylinders X).obj _ from z), hz, ?_⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hzy

/-- The start of the invertible cylinders is a trivial fibration. -/
theorem hasLiftingProperty_start [Quasicategory X] (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (stageCylinders.start X) := by
  refine ⟨fun {U D'} sq => CommSq.HasLift.mk' ?_⟩
  refine Classical.choice ?_
  rcases n with _ | m
  · let D : StageDiagram X (op ⦋0⦌) := SSet.yonedaEquiv D'
    let j₀ : Idx.{u} (op ⦋0⦌) := ⟨(0 : Fin 1)⟩
    let a : (StageChains j₀) _⦋0⦌ :=
      (Functor.const _).obj (⟨⟨j₀⟩, 𝟙 _⟩ : Stage (SimplicialThickening.mk j₀))
    let y : X _⦋0⦌ := (D.1 j₀).app _ a
    refine ⟨⟨SSet.yonedaEquiv.symm ((stageCylinders.constant X).app _ y), ?_, ?_⟩⟩
    · ext
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine StageDiagram.ext' (X := X) fun e j v => ?_
    obtain rfl : j = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    have hv : v = (StageChains j₀).map (SimplexCategory.const e.unop ⦋0⦌ 0).op a := by
      refine StageChains.ext (fun l => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
        fun l => Set.ext fun t => ?_
      obtain rfl : t = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      exact iff_of_true (v.obj l).path.right rfl
    refine Eq.trans (congrArg (fun φ => X.map φ y) (Quiver.Hom.unop_inj (Subsingleton.elim _ _) :
      startOperator v = (SimplexCategory.const e.unop ⦋0⦌ 0).op)) ?_
    exact (NatTrans.naturality_apply (D.1 j₀) (SimplexCategory.const e.unop ⦋0⦌ 0).op a).symm.trans
      (congrArg ((D.1 j₀).app e) hv.symm)
  · let D : StageDiagram X (op ⦋m + 1⦌) := SSet.yonedaEquiv D'
    have hD : ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm (D : (stageDiagrams X).obj _) =
        U ≫ stageCylinders.start X := by
      rw [Equiv.symm_apply_apply]
      exact sq.w.symm
    let L := lastVertex.{u} (m + 1)
    let O := omittable.{u} (Fin.last (m + 1))
    let B₁ := chainsWith (Stage.ProperOrLow O (j := L)) (Stage.properOrLow_mono O)
    have hle : properChains (Fin.last (m + 1)) ≤ B₁ := chainsWith_mono fun _ => Or.inl
    let toBd : (B₁ : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
      Subcomplex.lift (B₁.ι ≫ startsMap (m + 1)) (by
        rintro d _ ⟨x, rfl⟩
        exact startsMap_mem_boundary x.2)
    let shortBd : (∂Δ[m + 1] : SSet.{u}) ⟶ (B₁ : SSet.{u}) :=
      Subcomplex.lift (∂Δ[m + 1].ι ≫ shortMap (m + 1)) (by
        rintro d _ ⟨x, rfl⟩
        exact properOrLow_shortMap_boundary x.2)
    obtain ⟨F, hF, hF₀, hF₁⟩ := (Stage.lowToggle O).exists_cylinder_extension hle
      (CylinderBoundary.properHom U) (B₁.ι ≫ D.1 L.as) (toBd ≫ U ≫ stageCylinders.finish X)
      (by
        ext d x
        exact CylinderBoundary.properHom_start U hD x)
      (by
        ext d x
        exact CylinderBoundary.properHom_end U x fun hs =>
          startsMap_mem_boundary (Or.inl x.2) fun i =>
            let ⟨a, ha⟩ := hs ⟨i⟩
            ⟨a.down, congrArg ULift.down ha⟩)
    have hAvert : ∀ x : (Δ[m + 1] : SSet.{u}) _⦋0⦌,
        x ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun x hs => by
      obtain ⟨a, ha⟩ := hs 0
      obtain ⟨b, hb⟩ := hs (Fin.last (m + 1))
      exact (Fin.last_pos' (n := m + 1)).ne
        ((ha.symm.trans (congrArg _ (Subsingleton.elim (α := Fin 1) a b))).trans hb)
    obtain ⟨φ, hφ, hφ₀⟩ := exists_cylinder_extension_zero (∂Δ[m + 1]) hAvert
      (shortBd ▷ Δ[1] ≫ F) (shortMap (m + 1) ≫ D.1 L.as)
      (by rw [ι₀_comp_assoc, hF₀]; rfl)
      (fun k b _ _ => by
        let w : (B₁ : SSet.{u}) _⦋0⦌ := shortBd.app _
          ⟨(Δ[m + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b, hAvert _⟩
        let w' : (properChains.{u} (Fin.last (m + 1)) : SSet.{u}) _⦋0⦌ :=
          ⟨w.1, CylinderBoundary.mem_properChains_vertex w.1⟩
        obtain ⟨I⟩ := CylinderBoundary.properHom_invertible U w'
        refine ⟨I.ofEq ?_⟩
        exact (congrArg (fun ψ => ψ.app _ ((properChains.{u} (Fin.last (m + 1)) :
          SSet.{u}).σ 0 w', SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) hF).symm)
    let y : X.obj (op ⦋m + 1⦌) := SSet.yonedaEquiv (ι₁ ≫ φ)
    have hy' : SSet.yonedaEquiv.symm y = ι₁ ≫ φ := Equiv.symm_apply_apply _ _
    have hy : ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm y = U ≫ stageCylinders.finish X := by
      have hid : shortBd ≫ toBd = 𝟙 _ := by
        ext d x
        exact Subtype.ext (congrArg (fun ψ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] => ψ.app d x.1)
          (shortMap_comp_startsMap (m + 1)))
      rw [hy', ← ι₁_comp_assoc, hφ, ι₁_comp_assoc, hF₁, reassoc_of% hid]
    let N := nerve (Stage L)
    let S := chainsWith (Stage.ShortSet (j := L)) fun _ _ h hB a ha => hB a (h ha)
    let B₂ := chainsWith (Stage.ProperLowOrShort O (j := L)) (Stage.properLowOrShort_mono O)
    let P₁ : (N ⊗ Δ[1]).Subcomplex := B₁.preimage (fst N Δ[1])
    let P₂ : (N ⊗ Δ[1]).Subcomplex := B₂.preimage (fst N Δ[1])
    let Pₛ : (N ⊗ Δ[1]).Subcomplex := S.preimage (fst N Δ[1])
    obtain ⟨H, hH₁, hHₛ⟩ := exists_glue P₁ Pₛ P₂ (fun d x hx => hx)
      (lift (Subcomplex.lift (P₁.ι ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2))
        (P₁.ι ≫ snd _ _) ≫ F)
      (lift (Pₛ.ι ≫ fst _ _ ≫ startsMap (m + 1)) (Pₛ.ι ≫ snd _ _) ≫ φ)
      fun d x hA hB => by
        change F.app d ((⟨x.1, hA⟩ : (B₁ : SSet.{u}).obj d), x.2) =
          φ.app d ((startsMap (m + 1)).app d x.1, x.2)
        refine Eq.trans (congrArg (fun b : (B₁ : SSet.{u}).obj d => F.app d (b, x.2))
          (Subtype.ext (shortMap_startsMap x.1 hB).symm))
          (congrArg (fun ψ => ψ.app d (⟨_, startsMap_mem_boundary hA⟩, x.2)) hφ).symm
    have hle₂ : B₂ ≤ chainsWith (fun _ : Set (Stage L) => True) fun _ _ _ _ => trivial :=
      fun _ _ _ => trivial
    let G₂ : (B₂ : SSet.{u}) ⊗ Δ[1] ⟶ X :=
      Subcomplex.lift (B₂.ι ▷ Δ[1]) (B := P₂) (by rintro d _ ⟨x, rfl⟩; exact x.1.2) ≫ H
    obtain ⟨G', hG', hG₀, hG₁⟩ := (Stage.shortToggle O).exists_cylinder_extension hle₂ G₂
      (Subcomplex.ι _ ≫ D.1 L.as)
      (Subcomplex.ι _ ≫ startsMap (m + 1) ≫ SSet.yonedaEquiv.symm y)
      (by
        ext d x
        rcases x.2 with h | h
        · exact (hH₁ d _ _ h).trans (congrArg (fun ψ => ψ.app d ⟨x.1, h⟩) hF₀)
        · exact (hHₛ d _ _ h).trans ((congrArg (fun ψ => ψ.app d ((startsMap (m + 1)).app d x.1))
            hφ₀).trans (congrArg ((D.1 L.as).app d) (shortMap_startsMap x.1 h))))
      (by
        ext d x
        rcases x.2 with h | h
        · exact (hH₁ d _ _ h).trans ((congrArg (fun ψ => ψ.app d ⟨x.1, h⟩) hF₁).trans
            (congrArg (fun ψ : (∂Δ[m + 1] : SSet.{u}) ⟶ X =>
              ψ.app d (toBd.app d ⟨x.1, h⟩)) hy).symm)
        · exact (hHₛ d _ _ h).trans
            (congrArg (fun ψ => ψ.app d ((startsMap (m + 1)).app d x.1)) hy').symm)
    let top : N ⟶ (chainsWith (fun _ : Set (Stage L) => True) fun _ _ _ _ => trivial : SSet.{u}) :=
      Subcomplex.lift (𝟙 N) fun _ _ _ => trivial
    obtain ⟨z, hz, -, hzL⟩ := CylinderBoundary.exists_extension U y hy (top ▷ Δ[1] ≫ G')
      (by
        ext d ⟨x, t⟩
        have hx : Stage.ProperOrLow O (Set.range x.1.obj) := Or.inl x.2
        exact (congrArg (fun ψ => ψ.app d
            ((⟨x.1, Or.inl hx⟩ : (B₂ : SSet.{u}).obj d), t)) hG').trans
          ((hH₁ d (x.1, t) (show Stage.ProperLowOrShort O _ from Or.inl hx) hx).trans
            (congrArg (fun ψ => ψ.app d (x, t)) hF)))
      fun d v => congrArg (fun ψ => ψ.app d ⟨v, trivial⟩) hG₁
    refine ⟨⟨SSet.yonedaEquiv.symm (show (stageCylinders X).obj _ from z), hz, ?_⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine StageDiagram.ext_boundary (X := X) ?_ fun d v => ?_
    · refine Eq.trans ?_ hD.symm
      rw [← hz, Category.assoc]
      exact congrArg (∂Δ[m + 1].ι ≫ ·) (SSet.yonedaEquiv_symm_comp _ _).symm
    · exact (hzL d v _).trans (congrArg (fun ψ => ψ.app d ⟨v, trivial⟩) hG₀)

/-- The end of the invertible cylinders, as a trivial fibration. -/
theorem trivialFibrations_finish [Quasicategory X] :
    trivialFibrations (stageCylinders.finish X) := by
  have h := hasLiftingProperty_finish X
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

/-- The start of the invertible cylinders, as a trivial fibration. -/
theorem trivialFibrations_start [Quasicategory X] :
    trivialFibrations (stageCylinders.start X) := by
  have h := hasLiftingProperty_start X
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

/-- The families that the simplices give form an equivalence. -/
theorem isEquivalence_toStageDiagrams [Quasicategory X] : IsEquivalence (toStageDiagrams X) := by
  have := quasicategory_of_trivialFibrations (trivialFibrations_finish X)
  have := quasicategory_target_of_trivialFibrations (trivialFibrations_start X)
  have hf := isEquivalence_of_trivialFibration _ (hasLiftingProperty_finish X)
  have hs := isEquivalence_of_trivialFibration _ (hasLiftingProperty_start X)
  have hc : IsEquivalence (stageCylinders.constant X) :=
    hf.of_comp_right (by rw [stageCylinders.constant_finish]; exact isEquivalence_of_isIso (𝟙 X))
  exact stageCylinders.constant_start X ▸ hc.comp hs

end InfinityCat
