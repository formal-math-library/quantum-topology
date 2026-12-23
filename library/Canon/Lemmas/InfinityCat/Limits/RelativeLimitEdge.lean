import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Limits.SectionLimit

/-!
# Comparison with a coCartesian edge of cones

Let `p` be a coCartesian fibration over a quasicategory and let two edges of cones leave one
cone, ending at limit cones, their diagrams joined by a triangle with invertible third side.  If
the apex of one edge is coCartesian, so is that of the other.  So a pointwise limit of coCartesian
sections is a coCartesian section when pushforward keeps the limits in question.

## Main results

* `InfinityCat.IsFinalOver.exists_triangle`: triangles over a map to a final vertex.
* `InfinityCat.relativeLimitCones.isCoCartesianEdge_apex`: the apex edge is coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A horn at the vertex `0` extends to a triangle over a given one when its last vertex is final
over the map. -/
theorem IsFinalOver.exists_triangle {Z W : SSet.{u}} {π : Z ⟶ W} (e h : Z _⦋1⦌)
    (hs : Z.δ 1 h = Z.δ 1 e) (t : W _⦋2⦌) (h₂ : W.δ 2 t = π.app _ e)
    (h₁ : W.δ 1 t = π.app _ h) (hi₂ : IsFinalOver π (Z.δ 0 h)) :
    ∃ T : Z _⦋2⦌, Z.δ 2 T = e ∧ Z.δ 1 T = h ∧ π.app _ T = t := by
  obtain ⟨σ₀, h01, h02⟩ := exists_horn_two_zero e h hs
  have hA : ∀ b : (Δ[2] : SSet.{u}) _⦋0⦌, b ∈ (Λ[2, 0] : Subcomplex.{u} _).obj (op ⦋0⦌) :=
    fun b => by rw [SSet.horn_obj_zero]; trivial
  have hcomm : σ₀ ≫ π = Λ[2, 0].ι ≫ SSet.yonedaEquiv.symm t := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, h01, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₂.symm
    · rw [← Category.assoc, h02, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      change _ = stdSimplex.map _ ≫ _
      rw [yonedaEquiv_symm_naturality_left]
      exact congr_arg _ h₁.symm
  obtain ⟨F, hF, hFπ⟩ := IsFinalOver.exists_extension (Λ[2, 0] : Subcomplex.{u} _) hA σ₀
    (SSet.yonedaEquiv.symm t) hcomm fun n b _ hb => by
    have hlast : stdSimplex.asOrderHom b (Fin.last (n + 1)) = 2 := by
      have hu : Set.range (stdSimplex.asOrderHom b) ∪ {(0 : Fin 3)} = Set.univ := by
        by_contra hne
        exact hb ((mem_horn_iff _ _).2 hne)
      obtain ⟨i, hi⟩ | hi := Set.eq_univ_iff_forall.1 hu 2
      · exact le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
      · exact absurd (show (2 : Fin 3) = 0 from hi) (by decide)
    have h' := congrArg (fun φ : Δ[1] ⟶ Z => φ.app _ (stdSimplex.obj₀Equiv.symm 1)) h02
    have e : (⟨(Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
        hA _⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
        (horn₂₀.ι₀₂ : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 1) :=
      Subtype.ext (stdSimplex.ext _ _ fun _ => hlast)
    rw [e]
    exact (h'.trans (yonedaEquiv_symm_app_one h)) ▸ hi₂
  refine ⟨SSet.yonedaEquiv F, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h01, ← hF, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (Z.map _ _) = stdSimplex.map _ ≫ _
    rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← h02, ← hF, horn.ι_ι_assoc]
    change SSet.yonedaEquiv.symm (Z.map _ _) = stdSimplex.map _ ≫ _
    rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · rw [← SSet.yonedaEquiv_comp, hFπ, Equiv.apply_symm_apply]

namespace relativeLimitCones

variable {X S L : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **The apex of a comparison edge is coCartesian.**  If `e` and `e'` are edges of cones with
one source and final targets, over a triangle of diagrams with invertible third side, and the
apex of `e` is coCartesian, then so is the apex of `e'`. -/
theorem isCoCartesianEdge_apex (hq : IsCoCartesianFibration q)
    (e e' : (relativeLimitCones q L) _⦋1⦌)
    (hs : (relativeLimitCones q L).δ 1 e' = (relativeLimitCones q L).δ 1 e)
    (hi : IsFinalOver (toDiagrams q L) ((relativeLimitCones q L).δ 0 e))
    (hi' : IsFinalOver (toDiagrams q L) ((relativeLimitCones q L).δ 0 e'))
    (he : IsCoCartesianEdge q ((pullback.snd _ _ : relativeLimitCones q L ⟶ X).app _ e))
    (t : (relativeDiagrams q L) _⦋2⦌)
    (ht₂ : (relativeDiagrams q L).δ 2 t = (toDiagrams q L).app _ e)
    (ht₁ : (relativeDiagrams q L).δ 1 t = (toDiagrams q L).app _ e')
    (ht₀ : Nonempty (Edge.mk' ((relativeDiagrams q L).δ 0 t)).InvStruct) :
    IsCoCartesianEdge q ((pullback.snd _ _ : relativeLimitCones q L ⟶ X).app _ e') := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨I⟩ := ht₀
  let C := relativeLimitCones q L
  let π := toDiagrams q L
  obtain ⟨T, hT₂, hT₁, hTπ⟩ := IsFinalOver.exists_triangle e e' hs t ht₂ ht₁ hi'
  let m := C.δ 0 T
  have hm₁ : C.δ 1 m = C.δ 0 e := by
    rw [← hT₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm
  have hm₀ : C.δ 0 m = C.δ 0 e' := by
    rw [← hT₁]
    exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T
  have hπm : π.app _ m = (relativeDiagrams q L).δ 0 t := by rw [δ_naturality_apply, hTπ]
  -- the inverse of the comparison and its inverse
  have hstep : ∀ {x y : (relativeDiagrams q L) _⦋0⦌} {a : Edge x y} {b : Edge y x}
      (u : Edge.CompStruct a b (Edge.id x)) (m : C _⦋1⦌), π.app _ m = a.edge →
      IsFinalOver π (C.δ 1 m) →
      ∃ t : C _⦋2⦌, C.δ 2 t = m ∧ C.δ 1 t = C.σ 0 (C.δ 1 m) ∧ π.app _ (C.δ 0 t) = b.edge := by
    intro x y a b u m hm hsrc
    have hx : π.app _ (C.δ 1 m) = x := by rw [δ_naturality_apply, hm, a.src_eq]
    obtain ⟨t, ht₂, ht₁, htπ⟩ := IsFinalOver.exists_triangle m (C.σ 0 (C.δ 1 m))
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _) u.simplex (u.d₂.trans hm.symm)
      (by rw [σ_naturality_apply, hx, u.d₁, Edge.id_edge])
      ((congrArg (IsFinalOver π) (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).mpr hsrc)
    exact ⟨t, ht₂, ht₁, by rw [δ_naturality_apply, htπ, u.d₀]⟩
  obtain ⟨u, hu₂, hu₁, huπ⟩ := hstep I.homInvId m hπm (hm₁.symm ▸ hi)
  have hg₁ : C.δ 1 (C.δ 0 u) = C.δ 0 m := by
    rw [← hu₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) u).symm
  have hg₀ : C.δ 0 (C.δ 0 u) = C.δ 1 m := by
    refine (δ_comp_δ_self_apply (i := (0 : Fin 2)) u).trans ?_
    exact (congrArg _ hu₁).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  obtain ⟨u', hu'₂, hu'₁, -⟩ := hstep I.invHomId _ huπ (hg₁.symm ▸ hm₀.symm ▸ hi')
  let A := (pullback.snd _ _ : C ⟶ X)
  let g : Edge (C.δ 0 m) (C.δ 1 m) := Edge.mk (C.δ 0 u) hg₁ hg₀
  let s : Edge.CompStruct (Edge.mk' m) g (Edge.id _) :=
    Edge.CompStruct.mk u hu₂ rfl (hu₁.trans (Edge.id_edge _).symm)
  let k : Edge (C.δ 1 m) (C.δ 0 m) :=
    Edge.mk (C.δ 0 u')
      (((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) u').symm.trans
        (congrArg _ hu'₂)).trans hg₀)
      (((δ_comp_δ_self_apply (i := (0 : Fin 2)) u').trans (congrArg _ hu'₁)).trans
        ((δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans hg₁))
  let s' : Edge.CompStruct g k (Edge.id _) :=
    Edge.CompStruct.mk u' hu'₂ rfl (hu'₁.trans ((congrArg _ hg₁).trans (Edge.id_edge _).symm))
  have hinv : Nonempty (Edge.mk' (A.app _ m)).InvStruct := by
    have hg := (SSet.isInvertibleEdge_iff_isIso_homMk (g.map A)).1
      (SSet.isInvertibleEdge_of_left_right (g.map A)
        ((s'.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _)))
        ((s.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))))
    have hs := (Truncated.HomotopyCategory.homMk_comp_homMk
      ((s.map A).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))).toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _)
    obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk ((Edge.mk' m).map A)
      (IsIso.of_isIso_fac_right hs)
    exact ⟨J.ofEq rfl⟩
  have hcomp := IsCoCartesianEdge.long_of_triangle hq.1 (A.app _ T)
    (by rwa [← δ_naturality_apply, hT₂])
    (by
      rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_invStruct q hinv)
  rwa [← δ_naturality_apply, hT₁] at hcomp

end relativeLimitCones

end InfinityCat
