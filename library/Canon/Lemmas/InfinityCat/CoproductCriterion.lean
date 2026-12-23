/-
When edges with a common target are a coproduct.
-/
import Canon.Lemmas.InfinityCat.CoproductCocone
import Canon.Lemmas.InfinityCat.InitialTransformation

/-!
# Coproducts by copairing

A cocone is a colimit cocone as soon as every family of cocones on its diagram factors through it,
by a family of morphisms that need not be unique, and every endomorphism of its vertex that fixes
the cocone is invertible.  For a discrete diagram these conditions speak of families of morphisms
one by one.  The cocones on the diagram of a coproduct factor through it, and the factorisation is
invertible exactly when the cocone is a coproduct too.

## Main results

* `InfinityCat.isColimitCocone_of_exists_factor`: the criterion for all diagrams.
* `InfinityCat.DiscreteDiagram.isColimitCocone_family_of_exists`: the criterion for coproducts.
* `InfinityCat.DiscreteDiagram.exists_homMk_comp_eq`: morphisms out of a coproduct.
* `InfinityCat.DiscreteDiagram.isColimitCocone_family_iff_isInvertibleEdge`: two coproducts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

open MapEdge (cls)

variable {K X : SSet.{u}} [Quasicategory X]

/-- **Colimits by copairing.**  A cocone is a colimit cocone if every family of cocones on its
diagram factors through it and every endomorphism of its vertex that fixes it is invertible. -/
theorem isColimitCocone_of_exists_factor {p : K ⟶ X} {h : K ⊗ Δ[1] ⟶ X} {t : X _⦋0⦌}
    (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const t)
    (hex : ∀ (Z : SSet.{u}) (c : Z ⟶ X) (F : (K ⊗ Z) ⊗ Δ[1] ⟶ X), ι₀ ≫ F = fst K Z ≫ p →
      ι₁ ≫ F = snd K Z ≫ c → ∃ (g : Z ⊗ Δ[1] ⟶ X) (σ : (K ⊗ Z) ⊗ Δ[2] ⟶ X),
        ι₀ ≫ g = SSet.const t ∧ ι₁ ≫ g = c ∧
          (K ⊗ Z) ◁ SSet.stdSimplex.δ 2 ≫ σ = fst K Z ▷ Δ[1] ≫ h ∧
          (K ⊗ Z) ◁ SSet.stdSimplex.δ 0 ≫ σ = snd K Z ▷ Δ[1] ≫ g ∧
          (K ⊗ Z) ◁ SSet.stdSimplex.δ 1 ≫ σ = F)
    (hend : ∀ g : Edge t t, cls h h₀ h₁ ≫ constCls K g = cls h h₀ h₁ →
      X.IsInvertibleEdge g.edge) : IsColimitCocone h t := by
  let Z := altSlice p
  let z := altSlice.coconeVertexOf h t h₀ h₁
  obtain ⟨F, c, hF₀, hF₁, hF⟩ := altSlice.exists_lift_eq (𝟙 Z)
  obtain ⟨g, σ, g₀, g₁, s₂, s₀, s₁⟩ := hex Z c F hF₀ hF₁
  let r : (K ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ (K ⊗ Z) ⊗ (Δ[1] ⊗ Δ[1]) :=
    lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
      (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _))
  let G : (K ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ X := r ≫ (K ⊗ Z) ◁ squareToTriangle ≫ σ
  have hG₀ : ι₀ ≫ G = fst K (Z ⊗ Δ[1]) ≫ p := by
    rw [← h₀, ← whiskerLeft_fst_assoc K (fst Z Δ[1]), ← ι₀_comp_assoc, ← s₂]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove 0) (SSet.stdSimplex.asOrderHom q.2.2 l)))
  have hG₁ : ι₁ ≫ G = snd K (Z ⊗ Δ[1]) ≫ g := by
    refine Eq.trans ?_ ((α_ K Z Δ[1]).inv ≫= s₀)
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove a) (SSet.stdSimplex.asOrderHom q.2.2 l)))
  let H : Z ⊗ Δ[1] ⟶ Z := altSlice.lift G g hG₀ hG₁
  have hG : ∀ (i : Fin 2) (f : (K ⊗ Z) ⊗ Δ[1] ⟶ X) {j : Fin 3},
      (K ⊗ Z) ◁ SSet.stdSimplex.δ j ≫ σ = f →
      (∀ b : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) i b = j.succAbove b) →
      (K ◁ lift (𝟙 Z) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ▷ Δ[1] ≫ G = f := by
    intro i f j hf hij
    rw [← hf]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      hij (SSet.stdSimplex.asOrderHom q.2 l)))
  have H₀ : ι₀ ≫ H = SSet.const z := by
    refine (altSlice.comp_lift ι₀ G g hG₀ hG₁).trans ?_
    ext m w
    refine altSlice.obj_ext ?_ ?_
    · change (K ◁ yonedaEquiv.symm w) ▷ Δ[1] ≫ (K ◁ ι₀) ▷ Δ[1] ≫ G =
        (K ◁ SSet.stdSimplex.map _) ▷ Δ[1] ≫ fst K Δ[0] ▷ Δ[1] ≫ h
      refine (congrArg (_ ≫ ·) (hG 0 _ s₂ (by decide))).trans ?_
      simp only [← comp_whiskerRight_assoc, whiskerLeft_fst]
    · change yonedaEquiv.symm w ≫ ι₀ ≫ g = SSet.stdSimplex.map _ ≫ SSet.const t
      rw [g₀, comp_const, comp_const]
  have H₁ : ι₁ ≫ H = 𝟙 Z := by
    refine (altSlice.comp_lift ι₁ G g hG₀ hG₁).trans (Eq.trans ?_ hF)
    congr 1
    exact hG 1 F s₁ (by decide)
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h t h₀ h₁).2
    (isStronglyInitial_of_transformation H H₀ H₁
      ((altSlice.leftFibrations_forget p).isInvertibleEdge_of_map ?_))
  have ez : (altSlice.forget p).app _ z = t := SSet.yonedaEquiv_const _
  let e : Edge z z := (MapEdge.component H H₀ H₁ z).ofEq (SSet.const_app_vertex _ _) rfl
  exact hend ((e.map (altSlice.forget _)).ofEq ez ez)
    (altSlice.cls_comp_constCls_eq_of_edge h₀ h₁ h₀ h₁ e _ rfl)

namespace DiscreteDiagram

variable {S : Type u} {a : S → X _⦋0⦌} {b t : X _⦋0⦌}

omit [Quasicategory X] in
/-- The start of a family of edges. -/
theorem ι₀_family (e : ∀ s, Edge (a s) b) : ι₀ ≫ family (fun s => (e s).edge) = hom a :=
  hom_ext fun s => (symm_edge_app_zero (e s)).trans (hom_app_zero a s).symm

omit [Quasicategory X] in
/-- The end of a family of edges with a common target. -/
theorem ι₁_family (e : ∀ s, Edge (a s) b) :
    ι₁ ≫ family (fun s => (e s).edge) = SSet.const b :=
  hom_ext fun s => (symm_edge_app_one (e s)).trans (SSet.const_app_vertex _ _).symm

/-- A morphism carries a family of edges to another one exactly when it does so edge by edge. -/
theorem cls_family_comp_constCls_iff (i : ∀ s, Edge (a s) t) (e : ∀ s, Edge (a s) b)
    (g : Edge t b) :
    cls (family fun s => (i s).edge) (ι₀_family i) (ι₁_family i) ≫ constCls (sset S) g =
        cls (family fun s => (e s).edge) (ι₀_family e) (ι₁_family e) ↔
      ∀ s, homMk (i s).toTruncated ≫ homMk g.toTruncated = homMk (e s).toTruncated := by
  have hf : ∀ {b : X _⦋0⦌} (e : ∀ s, Edge (a s) b) (s : S),
      SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ family fun s => (e s).edge) = (e s).edge :=
    fun e s => Equiv.apply_symm_apply SSet.yonedaEquiv (e s).edge
  have hg : ∀ s : S, SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ constEdge (sset S) g) =
      g.edge := fun s => Equiv.apply_symm_apply SSet.yonedaEquiv g.edge
  have key : ∀ (c : sset S ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = hom a) (c₁ : ι₁ ≫ c = SSet.const b),
      cls (family fun s => (i s).edge) (ι₀_family i) (ι₁_family i) ≫ constCls (sset S) g =
        cls c c₀ c₁ → ∀ s, homMk (i s).toTruncated ≫ homMk g.toTruncated =
          homMk (edgeAt c s (a := a s) (b := b) (by rw [c₀, hom_app_zero])
            (by rw [c₁, SSet.const_app_vertex])).toTruncated := fun c c₀ c₁ hc s => by
    refine Eq.trans ?_ (homMk_edgeAt_comp (x := a s) (y := t) (z := b) hc s
      (by rw [ι₀_family, hom_app_zero]) (by rw [ι₁_family, SSet.const_app_vertex])
      (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex])
      (by rw [c₀, hom_app_zero]) (by rw [c₁, SSet.const_app_vertex]))
    congr 2
    · exact congrArg Edge.toTruncated (SSet.Edge.ext (hf i s).symm)
    · exact congrArg Edge.toTruncated (SSet.Edge.ext (hg s).symm)
  refine ⟨fun h s => (key _ _ _ h s).trans ?_, fun h => ?_⟩
  · exact congrArg (fun d => homMk (Edge.toTruncated d)) (SSet.Edge.ext (hf e s))
  · obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
      (cls (family fun s => (i s).edge) (ι₀_family i) (ι₁_family i) ≫ constCls (sset S) g)
    exact hc.symm.trans (cls_eq_of_forall c₀ c₁ (ι₀_family e) (ι₁_family e) fun s =>
      homMk_eq_of_edge_eq (hom_app_zero a s) (SSet.const_app_vertex _ _) rfl (hf e s)
        ((key c c₀ c₁ hc.symm s).symm.trans (h s)))

/-- **Coproducts by copairing.**  Edges with a common target `t` are a coproduct if every family of
tuples of morphisms factors through them, by a family of morphisms out of `t`, and every
endomorphism of `t` that fixes their classes is invertible. -/
theorem isColimitCocone_family_of_exists (i : ∀ s, Edge (a s) t)
    (hex : ∀ (Z : SSet.{u}) (c : Z ⟶ X) (F : S → (Z ⊗ Δ[1] ⟶ X)),
      (∀ s, ι₀ ≫ F s = SSet.const (a s)) → (∀ s, ι₁ ≫ F s = c) →
        ∃ (g : Z ⊗ Δ[1] ⟶ X) (σ : S → (Z ⊗ Δ[2] ⟶ X)), ι₀ ≫ g = SSet.const t ∧ ι₁ ≫ g = c ∧
          ∀ s, Z ◁ SSet.stdSimplex.δ 2 ≫ σ s = snd _ _ ≫ yonedaEquiv.symm (i s).edge ∧
            Z ◁ SSet.stdSimplex.δ 0 ≫ σ s = g ∧ Z ◁ SSet.stdSimplex.δ 1 ≫ σ s = F s)
    (hend : ∀ g : Edge t t, (∀ s, homMk (i s).toTruncated ≫ homMk g.toTruncated =
      homMk (i s).toTruncated) → X.IsInvertibleEdge g.edge) :
    IsColimitCocone (family fun s => (i s).edge) t := by
  refine isColimitCocone_of_exists_factor (ι₀_family i) (ι₁_family i) (fun Z c F h₀ h₁ => ?_)
    fun g hg => hend g ((cls_family_comp_constCls_iff i i g).1 hg)
  obtain ⟨g, σ, g₀, g₁, hσ⟩ := hex Z c (fun s => lift (SSet.const s) (𝟙 Z) ▷ Δ[1] ≫ F)
    (fun s => by rw [ι₀_comp_assoc, h₀, lift_fst_assoc, const_comp, hom_app_zero])
    (fun s => by rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp])
  refine ⟨g, (α_ _ _ _).hom ≫ FurtherTheory.DiscreteDiagram.mapFamily σ, g₀, g₁, ?_, ?_, ?_⟩
  all_goals ext m ⟨⟨s, z⟩, w⟩
  exacts [congrArg (fun φ : Z ⊗ Δ[1] ⟶ X => φ.app m (z, w)) (hσ s).1,
    congrArg (fun φ : Z ⊗ Δ[1] ⟶ X => φ.app m (z, w)) (hσ s).2.1,
    congrArg (fun φ : Z ⊗ Δ[1] ⟶ X => φ.app m (z, w)) (hσ s).2.2]

/-- **Morphisms out of a coproduct.** -/
theorem exists_homMk_comp_eq {i : ∀ s, Edge (a s) t}
    (hi : IsColimitCocone (family fun s => (i s).edge) t) (e : ∀ s, Edge (a s) b) :
    ∃ g : Edge t b, ∀ s, homMk (i s).toTruncated ≫ homMk g.toTruncated =
      homMk (e s).toTruncated := by
  obtain ⟨g, hg⟩ := hi.exists_cls_comp_constCls_eq (ι₀_family i) (ι₁_family i)
    (cls _ (ι₀_family e) (ι₁_family e))
  exact ⟨g, (cls_family_comp_constCls_iff i e g).1 hg⟩

/-- **Two coproducts.**  Edges out of the members of a coproduct are a coproduct exactly when the
morphism that they define is invertible. -/
theorem isColimitCocone_family_iff_isInvertibleEdge {i : ∀ s, Edge (a s) t}
    (hi : IsColimitCocone (family fun s => (i s).edge) t) {e : ∀ s, Edge (a s) b} (g : Edge t b)
    (hg : ∀ s, homMk (i s).toTruncated ≫ homMk g.toTruncated = homMk (e s).toTruncated) :
    IsColimitCocone (family fun s => (e s).edge) b ↔ X.IsInvertibleEdge g.edge := by
  obtain ⟨d, hd⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_family i) (ι₁_family i)
    (ι₀_family e) (ι₁_family e) g ((cls_family_comp_constCls_iff i e g).2 hg)
  have hs := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ t (ι₀_family i)
    (ι₁_family i)).1 hi
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ b (ι₀_family e) (ι₁_family e), ← hd]
  exact Iff.trans ⟨fun hs' => (hs.isInvertibleEdge hs' d).map _,
    fun h => hs.of_invertible_forget d h⟩ (isInvertibleEdge_iff_edge (d.map (altSlice.forget _)))

end DiscreteDiagram

end InfinityCat
