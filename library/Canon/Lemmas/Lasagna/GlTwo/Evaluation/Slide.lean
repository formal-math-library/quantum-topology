/-
Insertions commute with paths that stay inside a cap, and with each other up to sign.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Heights
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam

/-!
# Sliding and exchanging insertions

Along a path of parameters and heights that stays in the cap of a point the family without the
point is the disjoint union of the family with it and of the section, in its moving ball, so
inserting commutes with the maps of the path.  Two insertions at one height commute with the
Koszul sign.

## Main results

* `CappedSystem.pathMap_ins`: insertions commute with paths.
* `CappedSystem.ins_ins`: two insertions commute up to sign.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {J : Finset ι} {i : ι} {γ : ℝ → P × ℝ}

omit [FiniteDimensional ℝ P] in
/-- Every path in the cap of a point is transversal for its section. -/
theorem isTransversal_sect (hγ : ContDiff ℝ ∞ γ)
    (hrest : ∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1)
    (hi : ∀ t, γ t ∈ (X.sect i).dom) : (X.sect i).IsTransversal γ := by
  refine ⟨hγ, hrest, hi, fun U g hg z hz y => ?_⟩
  obtain ⟨v, hv⟩ := (X.sect_regular' i _ (hi z.2)).2 U g hg z.1 hz y
  refine ⟨(v, 0), ?_⟩
  rw [LevelFamily.fderiv_comp_pathPoint hγ hg hz.1]
  simpa [pathPoint] using hv

/-- A path that is transversal for the family with a point is so for the family without it, in
the cap of the point. -/
theorem isTransversal_erase (hiJ : i ∈ J) (hγ : (X.family J).IsTransversal γ)
    (hi : ∀ t, γ t ∈ (X.sect i).dom) : (X.family (J.erase i)).IsTransversal γ :=
  (X.isUnion' J i hiJ).isTransversal (fun t => ⟨hγ.2.2.1 t, hi t⟩) hγ
    (X.isTransversal_sect hγ.1 hγ.2.1 hi)

variable {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)

/-- **Insertions commute with paths in a cap.** -/
theorem pathMap_ins (hiJ : i ∈ J) (hγ : (X.family J).IsTransversal γ)
    (hi : ∀ t, γ t ∈ (X.sect i).dom) (ha : X.IsLevel J (γ 0)) (hb : X.IsLevel J (γ 1))
    {a b c : ℤ} (e : a + b = c) (y : A.space (X.sectLink (hi 0)) b) :
    A.pathMap (X.isTransversal_erase hiJ hγ hi) (X.isLevelLink_link (ha.erase hiJ (hi 0)))
        (X.isLevelLink_link (hb.erase hiJ (hi 1))) c ∘ₗ X.ins B hiJ ha (hi 0) e y =
      X.ins B hiJ hb (hi 1) e (A.pathMap (X.isTransversal_sect hγ.1 hγ.2.1 hi)
        (X.isLevelLink_sectLink (hi 0)) (X.isLevelLink_sectLink (hi 1)) b y) ∘ₗ
      A.pathMap hγ (X.isLevelLink_link ha) (X.isLevelLink_link hb) a := by
  ext x
  have hU := X.isTransversal_erase hiJ hγ hi
  have hS := X.isTransversal_sect hγ.1 hγ.2.1 hi
  have h₀ := X.isLevelLink_insert hiJ ha (hi 0)
  have h₁ := X.isLevelLink_insert hiJ hb (hi 1)
  obtain ⟨S, hS₁⟩ := LevelFamily.exists_pathCobordism hγ (X.isLevelLink_link ha)
    (X.isLevelLink_link hb)
  obtain ⟨S', hS₂⟩ := LevelFamily.exists_pathCobordism hS (X.isLevelLink_sectLink (hi 0))
    (X.isLevelLink_sectLink (hi 1))
  obtain ⟨T, hT⟩ := LevelFamily.exists_pathCobordism hU h₀ h₁
  have hTU := (X.isUnion' J i hiJ).isUnionOf (fun t => ⟨hγ.2.2.1 t, hi t⟩) hγ hS hS₁ hS₂ hT
  have ho : ContDiff ℝ ∞ fun t => X.centre i (γ t).1 :=
    (X.centre_contDiff' i).comp (contDiff_fst.comp hγ.1)
  have hρ : ContDiff ℝ ∞ fun t => X.radius i (γ t) := by
    refine (X.radius_contDiff' i).comp_contDiff hγ.1 fun t => ?_
    have h := hi t
    rw [X.dom_sect'] at h
    exact h
  obtain ⟨ε, hε, hb0, ht1⟩ := hγ.2.1
  have key := B.mul_natural' (fun t => X.centre i (γ t).1) (fun t => X.radius i (γ t)) ho hρ
    (X.isBallSplit hiJ ha (hi 0)) (X.isBallSplit hiJ hb (hi 1)) S S' T
    ⟨ε, hε, fun t ht => by simp [hb0 t ht], fun t ht => by simp [ht1 t ht]⟩
    (fun t => X.radius_pos (hi t))
    (fun z hz => X.family_notMem_ball' J i hiJ _ (hγ.2.2.1 z.2) (hi z.2) z.1
      ((Set.ext_iff.1 hS₁.1 z).1 hz))
    (fun z hz => X.sect_mem_ball' i _ (hi z.2) z.1 ((Set.ext_iff.1 hS₂.1 z).1 hz)) hTU e x y
  simp only [ins, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.compr₂_apply]
  rw [← LinearMap.comp_apply, A.pathMap_comp_relabel hU _ h₀ (X.isLevelLink_link _)
      (X.isLevelLink_link (hb.erase hiJ (hi 1))),
    ← A.relabel_comp_pathMap hU (hb.erase hiJ (hi 1)).isRegular h₀ h₁
      (X.isLevelLink_link (hb.erase hiJ (hi 1))), LinearMap.comp_apply,
    A.pathMap_eq hU h₀ h₁ hT, key, A.pathMap_eq hS _ _ hS₂, A.pathMap_eq hγ _ _ hS₁]

/-- **Two insertions at one height commute with the Koszul sign.** -/
theorem ins_ins {q : P × ℝ} {j : ι} (hij : i ≠ j) (hiJ : i ∈ J) (hjJ : j ∈ J)
    (h : X.IsLevel J q) (hi : q ∈ (X.sect i).dom) (hj : q ∈ (X.sect j).dom)
    (hjiJ : j ∈ J.erase i) (hijJ : i ∈ J.erase j) (heq : (J.erase i).erase j = (J.erase j).erase i)
    {n a b na nb m : ℤ} (ea : n + a = na) (eb : n + b = nb) (e₁ : na + b = m) (e₂ : nb + a = m)
    (y : A.space (X.sectLink hi) a) (z : A.space (X.sectLink hj) b)
    (hT : (X.family ((J.erase i).erase j)).IsLevelLink q
      (X.link ((h.erase hjJ hj).erase hijJ hi))) :
    A.relabel ((h.erase hiJ hi).erase hjiJ hj).isRegular
        (X.isLevelLink_link ((h.erase hiJ hi).erase hjiJ hj)) hT m ∘ₗ
      X.ins B hjiJ (h.erase hiJ hi) hj e₁ z ∘ₗ X.ins B hiJ h hi ea y =
      ((-1 : k) ^ (a * b)) •
        (X.ins B hijJ (h.erase hjJ hj) hi e₂ y ∘ₗ X.ins B hjJ h hj eb z) := by
  ext x
  set hK := (h.erase hiJ hi).erase hjiJ hj
  set h₁' := h.erase hiJ hi
  set h₂' := h.erase hjJ hj
  -- the two links with both sections
  have s₁ := X.isBallSplit hiJ h hi
  have s₂ := X.isBallSplit hjJ h hj
  have hsect : ∀ {l : ι} (hl : q ∈ (X.sect l).dom), (X.sectLink hl).2.carrier ⊆
      Metric.ball (X.centre l q.1) (X.radius l q) := fun {l} hl x hx =>
    X.sect_mem_ball' l q hl x ((Set.ext_iff.1 (X.isLevelLink_sectLink hl).1 x).1 hx)
  have hins : ∀ {l : ι} (hlJ : l ∈ J) (hl : q ∈ (X.sect l).dom) {m : ι}
      (hm : q ∈ (X.sect m).dom), m ∈ J → m ≠ l →
      IsBallSplit ((X.link h).insert (X.sectLink hl) (X.isBallSplit hlJ h hl)) (X.sectLink hm)
        (X.centre m q.1) (X.radius m q) := by
    intro l hlJ hl m hm hmJ hml
    refine ⟨hsect hm, Set.disjoint_left.2 fun x hx => ?_, X.radius_pos hm⟩
    have hx' := (Set.ext_iff.1 (X.isLevelLink_insert hlJ h hl).1 x).1 hx
    exact X.family_notMem_ball' (J.erase l) m (Finset.mem_erase.2 ⟨hml, hmJ⟩) q
      (h.erase hlJ hl).mem hm x hx'
  have t₁ := hins hiJ hi hj hjJ hij.symm
  have t₂ := hins hjJ hj hi hiJ hij
  have hdisj := X.balls_disjoint' i j hij q hi hj
  have L₁ : (X.family ((J.erase i).erase j)).IsLevelLink q
      (((X.link h).insert (X.sectLink hi) s₁).insert (X.sectLink hj) t₁) :=
    (X.isUnion' (J.erase i) j hjiJ).isLevelLink_append ⟨h₁'.mem, hj⟩ h₁'.isRegular
      (X.sect_regular' j q hj) (X.isLevelLink_insert hiJ h hi) (X.isLevelLink_sectLink hj)
      t₁.disjoint
  have L₂' : (X.family ((J.erase j).erase i)).IsLevelLink q
      (((X.link h).insert (X.sectLink hj) s₂).insert (X.sectLink hi) t₂) :=
    (X.isUnion' (J.erase j) i hijJ).isLevelLink_append ⟨h₂'.mem, hi⟩ h₂'.isRegular
      (X.sect_regular' i q hi) (X.isLevelLink_insert hjJ h hj) (X.isLevelLink_sectLink hi)
      t₂.disjoint
  have L₂ : (X.family ((J.erase i).erase j)).IsLevelLink q
      (((X.link h).insert (X.sectLink hj) s₂).insert (X.sectLink hi) t₂) := heq ▸ L₂'
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hK.isRegular.isTransversal_const L₁ L₂
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 L₁.1 x).symm
  -- insertions written on the inserted links
  have expand : ∀ {K : Finset ι} {l : ι} (hlK : l ∈ K) (hl' : X.IsLevel K q)
      (hl : q ∈ (X.sect l).dom) {M M' : SpaceLink} (hM : (X.family K).IsLevelLink q M)
      (hs : IsBallSplit M (X.sectLink hl) (X.centre l q.1) (X.radius l q))
      (hM' : (X.family (K.erase l)).IsLevelLink q M') {u v w : ℤ} (e : u + v = w)
      (x : A.space M u) (y : A.space (X.sectLink hl) v),
      A.relabel (hl'.erase hlK hl).isRegular (X.isLevelLink_link (hl'.erase hlK hl)) hM' w
          (X.ins B hlK hl' hl e y (A.relabel hl'.isRegular hM (X.isLevelLink_link hl') u x)) =
        A.relabel (hl'.erase hlK hl).isRegular
          ((X.isUnion' K l hlK).isLevelLink_append ⟨hl'.mem, hl⟩ hl'.isRegular
            (X.sect_regular' l q hl) hM (X.isLevelLink_sectLink hl) hs.disjoint) hM' w
          (B.mul hs e x y) := by
    intro K l hlK hl' hl M M' hM hs hM' u v w e x y
    have hu := X.isUnion' K l hlK
    have hγ := hl'.isRegular.isTransversal_const
    have hS := (X.sect_regular' l q hl).isTransversal_const
    have hR := (hl'.erase hlK hl).isRegular
    obtain ⟨S, hS₁⟩ := LevelFamily.exists_pathCobordism hγ hM (X.isLevelLink_link hl')
    obtain ⟨S', hS₂⟩ := LevelFamily.exists_pathCobordism hS (X.isLevelLink_sectLink hl)
      (X.isLevelLink_sectLink hl)
    have h₀ : (X.family (K.erase l)).IsLevelLink q (M.insert (X.sectLink hl) hs) :=
      hu.isLevelLink_append ⟨hl'.mem, hl⟩ hl'.isRegular (X.sect_regular' l q hl) hM
        (X.isLevelLink_sectLink hl) hs.disjoint
    have h₁ := X.isLevelLink_insert hlK hl' hl
    obtain ⟨T, hT'⟩ := LevelFamily.exists_pathCobordism hR.isTransversal_const h₀ h₁
    have hTU := hu.isUnionOf (fun _ => ⟨hl'.mem, hl⟩) hγ hS hS₁ hS₂ hT'
    have key := B.mul_natural' (fun _ => X.centre l q.1) (fun _ => X.radius l q) contDiff_const
      contDiff_const hs (X.isBallSplit hlK hl' hl) S S' T
      ⟨1, one_pos, fun t _ => ⟨rfl, rfl⟩, fun t _ => ⟨rfl, rfl⟩⟩
      (fun _ => X.radius_pos hl)
      (fun z hz => X.family_notMem_ball' K l hlK q hl'.mem hl z.1
        ((Set.ext_iff.1 hS₁.1 z).1 hz))
      (fun z hz => X.sect_mem_ball' l q hl z.1 ((Set.ext_iff.1 hS₂.1 z).1 hz)) hTU e x y
    have hid : A.map S' v y = y := by
      rw [← A.pathMap_eq hS (X.isLevelLink_sectLink hl) (X.isLevelLink_sectLink hl) hS₂]
      exact LinearMap.congr_fun (A.pathMap_const (X.sect_regular' l q hl)
        (X.isLevelLink_sectLink hl) v) y
    rw [hid, ← A.pathMap_eq hγ hM (X.isLevelLink_link hl') hS₁,
      ← A.pathMap_eq hR.isTransversal_const h₀ h₁ hT'] at key
    simp only [ins, LinearMap.flip_apply, LinearMap.compr₂_apply]
    rw [← LinearMap.comp_apply (f := A.relabel _ _ _ _), A.relabel_relabel]
    show A.relabel hR h₁ hM' w (B.mul _ e (A.pathMap hγ hM (X.isLevelLink_link hl') u x) y) = _
    rw [← key, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (A.relabel_relabel hR h₀ h₁ hM' w) _
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  have hT' : (X.family ((J.erase j).erase i)).IsLevelLink q
      (X.link (h₂'.erase hijJ hi)) := X.isLevelLink_link _
  have left : A.relabel hK.isRegular (X.isLevelLink_link hK) hT m
      (X.ins B hjiJ h₁' hj e₁ z (X.ins B hiJ h hi ea y x)) =
      A.relabel hK.isRegular L₁ hT m (B.mul t₁ e₁ (B.mul s₁ ea x y) z) := by
    conv_lhs => arg 2; arg 2; simp only [ins, LinearMap.flip_apply, LinearMap.compr₂_apply]
    exact expand hjiJ h₁' hj (X.isLevelLink_insert hiJ h hi) t₁ hT e₁ _ z
  have right : X.ins B hijJ h₂' hi e₂ y (X.ins B hjJ h hj eb z x) =
      A.relabel (h₂'.erase hijJ hi).isRegular L₂' hT' m (B.mul t₂ e₂ (B.mul s₂ eb x z) y) := by
    have h' := expand hijJ h₂' hi (X.isLevelLink_insert hjJ h hj) t₂ hT' e₂ (B.mul s₂ eb x z) y
    rw [A.pathMap_const (h₂'.erase hijJ hi).isRegular hT' m] at h'
    exact h'
  rw [left, right]
  have hconv : ∀ {K K' : Finset ι} (_ : K = K') (hr : (X.family K).IsRegular q)
      (hr' : (X.family K').IsRegular q) {M M' : SpaceLink}
      (a₁ : (X.family K).IsLevelLink q M) (a₂ : (X.family K).IsLevelLink q M')
      (b₁ : (X.family K').IsLevelLink q M) (b₂ : (X.family K').IsLevelLink q M'),
      A.relabel hr a₁ a₂ m = A.relabel hr' b₁ b₂ m := by
    rintro K K' rfl _ _ M M' _ _ _ _
    rfl
  have hcomm := B.mul_comm' s₁ s₂ t₁ t₂ hdisj C hprod ea eb e₁ e₂ x y z
  rw [← A.pathMap_eq hK.isRegular.isTransversal_const L₁ L₂ hC] at hcomm
  rw [← LinearMap.congr_fun (A.relabel_relabel hK.isRegular L₁ L₂ hT m), LinearMap.comp_apply]
  show A.relabel hK.isRegular L₂ hT m (A.relabel hK.isRegular L₁ L₂ m _) = _
  rw [show A.relabel hK.isRegular L₁ L₂ m (B.mul t₁ e₁ (B.mul s₁ ea x y) z) = _ from hcomm,
    map_smul, hconv heq hK.isRegular (h₂'.erase hijJ hi).isRegular L₂ hT L₂' hT']

end Lasagna.GlTwo.CappedSystem

end
