import Canon.Lemmas.InfinityCat.PrLDuality.Contraction
import Canon.Lemmas.InfinityCat.PrLDuality.Mate

/-!
# Mates with given counit

A counit family is the counit of a mate, and the mate can be prescribed over a simplicial subset
of the objects: the arrows into values contract onto the identity arrows.

## Main results

* `InfinityCat.exists_isMate_extension`, `InfinityCat.exists_isMate`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K : SSet.{u}} [Quasicategory D] {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C}
  {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D}

/-- A mate given over a simplicial subset, with the restriction of a counit family as its values
at the identity arrows, extends to a mate with that counit. -/
theorem exists_isMate_extension (h : IsCounitFamily F G ε) (A : (D ⊗ K).Subcomplex)
    (ψ₀ : arrowsTo (A.ι ≫ G) ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ ψ₀ = lift (arrowsTo.source (A.ι ≫ G))
      (arrowsTo.base (A.ι ≫ G) ≫ A.ι ≫ snd D K) ≫ F)
    (h₁ : ι₁ ≫ ψ₀ = arrowsTo.base (A.ι ≫ G) ≫ A.ι ≫ fst D K)
    (hε : (arrowsTo.idArrow (A.ι ≫ G) ▷ Δ[1]) ≫ ψ₀ = (A.ι ▷ Δ[1]) ≫ ε) :
    ∃ ψ, IsMate F G ψ ∧ (arrowsTo.map A.ι rfl ▷ Δ[1]) ≫ ψ = ψ₀ ∧
      (arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ = ε := by
  let W := arrowsTo G
  obtain ⟨H, hHb, hHz, -, hH₀, hH₁⟩ := arrowsTo.exists_contraction G
  let P : W.Subcomplex := A.preimage (arrowsTo.base G)
  let b : (P : SSet.{u}) ⟶ (A : SSet.{u}) := A.fromPreimage (arrowsTo.base G)
  have hb : b ≫ A.ι = P.ι ≫ arrowsTo.base G := rfl
  let φ : (P : SSet.{u}) ⟶ arrowsTo (A.ι ≫ G) :=
    arrowsTo.mk b (arrowsTo.homotopy P.ι) (by
      rw [arrowsTo.ι₁_homotopy, ← Category.assoc b A.ι G, hb])
  have hφs : φ ≫ arrowsTo.source _ = P.ι ≫ arrowsTo.source G := by
    rw [arrowsTo.comp_source, arrowsTo.homotopy_mk, arrowsTo.comp_source]
  have hφb : φ ≫ arrowsTo.base _ = b := arrowsTo.mk_base _ _ _
  have hsw : ∀ (Y : SSet.{u}),
      lift (snd Y Δ[1]) (fst Y Δ[1]) ≫ lift (snd Δ[1] Y) (fst Δ[1] Y) = 𝟙 _ := fun Y => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  let Ψ₀ : Δ[1] ⊗ (P : SSet.{u}) ⟶ D := lift (snd _ _) (fst _ _) ≫ (φ ▷ Δ[1]) ≫ ψ₀
  have swap₀ : ∀ {Y : SSet.{u}} (k : Y ⊗ Δ[1] ⟶ D),
      HomInitial.endMap 0 Y ≫ lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ k = ι₀ ≫ k := fun k => by
    rw [← endMap_zero_swap]
  have swap₁ : ∀ {Y : SSet.{u}} (k : Y ⊗ Δ[1] ⟶ D),
      HomInitial.endMap 1 Y ≫ lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ k = ι₁ ≫ k := fun k => by
    rw [← endMap_one_swap]
  have hΨ₀ : HomInitial.endMap 0 _ ≫ Ψ₀ =
      P.ι ≫ lift (arrowsTo.source G) (arrowsTo.base G ≫ snd D K) ≫ F := by
    rw [swap₀, ι₀_comp_assoc, h₀, ← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ F) ?_).trans (Category.assoc _ _ _)
    simp only [comp_lift, hφs, Category.assoc]
    rw [reassoc_of% hφb, ← Category.assoc b, hb, Category.assoc]
  have hΨ₁ : HomInitial.endMap 1 _ ≫ Ψ₀ = P.ι ≫ arrowsTo.base G ≫ fst D K := by
    rw [swap₁, ι₁_comp_assoc, h₁, ← Category.assoc φ, hφb, ← Category.assoc b, hb,
      Category.assoc]
  obtain ⟨Ψ, hΨA, hΨz, hΨ₀', hΨ₁'⟩ :=
    exists_cylinder_of_contraction (z := arrowsTo.idArrow G) arrowsTo.idArrow_base H hHb hHz
      hH₀ hH₁ (lift (arrowsTo.source G) (arrowsTo.base G ≫ snd D K) ≫ F) (fst D K) A Ψ₀
      hΨ₀ hΨ₁ (lift (snd _ _) (fst _ _) ≫ ε)
      (by
        rw [swap₀, h.start, ← Category.assoc, comp_lift, arrowsTo.idArrow_source,
          ← Category.assoc, arrowsTo.idArrow_base, Category.id_comp])
      (by rw [swap₁, h.finish])
      fun d t w hw hwz => by
        let a : (A : SSet.{u}).obj d := ⟨(arrowsTo.base G).app d w, hw⟩
        have hwa : φ.app d ⟨w, hw⟩ = (arrowsTo.idArrow (A.ι ≫ G)).app d a := by
          let s : (A : SSet.{u}) ⟶ (P : SSet.{u}) :=
            Subcomplex.lift (A.ι ≫ arrowsTo.idArrow G) (by
              rintro k _ ⟨y, rfl⟩
              change (arrowsTo.base G).app k ((arrowsTo.idArrow G).app k y.1) ∈ A.obj k
              exact (ConcreteCategory.congr_hom (NatTrans.congr_app
                (arrowsTo.idArrow_base (g := G)) k) y.1).symm ▸ y.2)
          have hs : s ≫ P.ι = A.ι ≫ arrowsTo.idArrow G := rfl
          have e : s ≫ φ = arrowsTo.idArrow (A.ι ≫ G) := by
            refine arrowsTo.hom_ext ?_ ?_
            · rw [Category.assoc, hφb, arrowsTo.idArrow_base, ← cancel_mono A.ι,
                Category.assoc, hb, Category.id_comp, ← Category.assoc, hs, Category.assoc,
                arrowsTo.idArrow_base, Category.comp_id]
            · rw [arrowsTo.homotopy_comp, arrowsTo.homotopy_mk, ← arrowsTo.homotopy_comp,
                hs, arrowsTo.homotopy_comp, arrowsTo.homotopy_idArrow,
                arrowsTo.homotopy_idArrow, whiskerRight_fst_assoc]
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)
          exact congrArg (φ.app d) (Subtype.ext hwz)
        refine (congrArg (fun y => ψ₀.app d (y, t)) hwa).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hε d)
          (show ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d from (a, t))
  let ψ : W ⊗ Δ[1] ⟶ D := lift (snd _ _) (fst _ _) ≫ Ψ
  have hψε : (arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ = ε := by
    have := congrArg (lift (snd (D ⊗ K : SSet.{u}) Δ[1]) (fst _ _) ≫ ·) hΨz
    rw [← Category.assoc (lift (snd (D ⊗ K : SSet.{u}) Δ[1]) (fst _ _)) _ ε, hsw,
      Category.id_comp] at this
    exact this
  refine ⟨ψ, ⟨?_, ?_, fun x => ?_⟩, ?_, hψε⟩
  · rw [← swap₀, ← Category.assoc (lift (snd Δ[1] W) _), comp_lift, lift_fst, lift_snd,
      lift_fst_snd, Category.id_comp, hΨ₀']
  · rw [← swap₁, ← Category.assoc (lift (snd Δ[1] W) _), comp_lift, lift_fst, lift_snd,
      lift_fst_snd, Category.id_comp, hΨ₁']
  · rw [hψε]
    exact h.terminal x
  · let j : arrowsTo (A.ι ≫ G) ⟶ (P : SSet.{u}) :=
      Subcomplex.lift (arrowsTo.map A.ι rfl) (by
        rintro k _ ⟨y, rfl⟩
        change (arrowsTo.map A.ι rfl ≫ arrowsTo.base G).app k y ∈ A.obj k
        rw [arrowsTo.map_base]
        exact ((arrowsTo.base (A.ι ≫ G)).app k y).2)
    have hjP : j ≫ P.ι = arrowsTo.map A.ι rfl := rfl
    have hj : j ≫ φ = 𝟙 _ := by
      refine arrowsTo.hom_ext ?_ ?_
      · rw [Category.assoc, hφb, Category.id_comp, ← cancel_mono A.ι, Category.assoc, hb,
          ← Category.assoc, hjP, arrowsTo.map_base]
      · rw [arrowsTo.homotopy_comp, arrowsTo.homotopy_mk, ← arrowsTo.homotopy_comp,
          hjP, ← Category.id_comp (arrowsTo.map A.ι rfl),
          arrowsTo.homotopy_comp_map]
    have := congrArg (fun k => (j ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ k) hΨA
    rw [show lift (snd (P : SSet.{u}) Δ[1]) (fst _ _) ≫ Ψ₀ = (φ ▷ Δ[1]) ≫ ψ₀ from by
      rw [← Category.assoc, hsw, Category.id_comp], ← comp_whiskerRight_assoc, hj,
      id_whiskerRight, Category.id_comp] at this
    exact this

/-- A counit family is the counit of a mate. -/
theorem exists_isMate (h : IsCounitFamily F G ε) :
    ∃ ψ, IsMate F G ψ ∧ (arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ = ε := by
  have he : ∀ k, IsEmpty (((⊥ : (D ⊗ K).Subcomplex) : SSet.{u}).obj k) := fun k => ⟨fun x => x.2⟩
  obtain ⟨ψ, hψ, -, hε⟩ := exists_isMate_extension h ⊥
    (fst _ _ ≫ arrowsTo.base _ ≫ (⊥ : (D ⊗ K).Subcomplex).ι ≫ fst D K)
    (by ext k y; exact (he k).elim ((arrowsTo.base _).app k y))
    (by ext k y; exact (he k).elim ((arrowsTo.base _).app k y))
    (by ext k ⟨y, _⟩; exact (he k).elim y)
  exact ⟨ψ, hψ, hε⟩

end InfinityCat
