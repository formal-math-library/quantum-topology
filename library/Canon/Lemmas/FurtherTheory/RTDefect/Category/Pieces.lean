/-
Realisations of complexes in the union of two triangulated manifolds.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Unions
import Canon.Lemmas.FurtherTheory.RTDefect.LinearRealisation

/-!
# Realisations of two pieces

If two manifolds triangulated by complexes cover a third one and meet exactly in the points that
the complexes have in common, then the union of the complexes triangulates the third manifold.

## Main results

* `FurtherTheory.RTDefect.exists_isRealisation_of_cover`: this statement.
* `FurtherTheory.RTDefect.exists_isRealisation_map`: complexes with their vertices renamed.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex
open FieldTheoryResults.RTDefect (realise realise_eq)

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X₀ X : Type} [TopologicalSpace X₀] [ChartedSpace H X₀]
  [IsManifold I 1 X₀] [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {o₀ : Manifold.Orientation I X₀} {o : Manifold.Orientation I X} {d : ℕ}

/-- A map that carries one triangulation into another and preserves orientations at interior points
keeps the signs of simplices. -/
theorem hasSimplexSign_of_piece {T₀ : TriangulationB X₀} {T : TriangulationB X} {j : X₀ → X}
    {g : Fin T₀.numVertices → Fin T.numVertices} (hg : Function.Injective g)
    (hmem : ∀ s ∈ T₀.faces, s.image g ∈ T.faces)
    (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (g a) = (y : Fin T₀.numVertices → ℝ) a) →
        T.toHomeomorph y' = j (T₀.toHomeomorph y))
    (hj : MDifferentiable I I j) (hp : ∀ x, I.IsInteriorPoint x → o₀.PreservesAt o j x)
    {a : Fin (d + 2) → Fin T₀.numVertices} {ε : ℤˣ} (h : HasSimplexSign T₀ o₀ a ε) :
    HasSimplexSign T o (g ∘ a) ε := by
  obtain ⟨ha, hs, F, hF, hpres⟩ := h
  have hd : ∀ t, MDifferentiableAt (𝓡 (d + 1)) I F t := fun t => by
    by_contra hd
    obtain ⟨A, hA, -⟩ := hpres t
    have h1 : A (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) = 0 :=
      (hA _).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
    have : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = 0 := A.map_eq_zero_iff.1 h1
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z 0) this
  have hi : ∀ t, I.IsInteriorPoint (F t) := fun t => by
    obtain ⟨A, hA, -⟩ := hpres t
    refine (hd t).isInteriorPoint_of_surjective_mfderiv (fun w => ?_)
      BoundarylessManifold.isInteriorPoint
    obtain ⟨v, rfl⟩ := A.surjective w
    exact ⟨v, (hA v).symm⟩
  refine ⟨hg.comp ha, image_image (f := a) (g := g) ▸ hmem _ hs, j ∘ F, fun t => ?_, fun t => ?_⟩
  · refine (congrArg j (hF t)).trans (happly _ _ fun b => ?_).symm
    show (stdSimplex.map (g ∘ a) (TriangulationB.barycentric t) : Fin T.numVertices → ℝ) (g b) = _
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact sum_congr (filter_congr fun c _ => hg.eq_iff) fun _ _ => rfl
  · refine Manifold.Orientation.PreservesAt.comp ?_ (hpres t) (hj _) (hd t)
    split_ifs
    · exact hp _ (hi t)
    · exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hp _ (hi t))

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P R : StratifiedComplex L c}

/-- A realised complex in a part of a triangulated manifold, as a subcomplex: its simplices are of
class `C¹` there and have their signs. -/
theorem isRealisation_part (hd : d + 1 + c = n) (k : Sub P R) {T₀ : TriangulationB X₀}
    {w : Fin T₀.numVertices → ℕ} (h₀ : IsRealisation P T₀ w o₀ (d + 1)) {T : TriangulationB X}
    {v : Fin T.numVertices → ℕ} (hv : Function.Injective v)
    (hT : ∀ s, s ∈ T.faces ↔ s.image v ∈ R.faces)
    (hr : ∀ t ∈ R.faces, (t : Set ℕ) ⊆ Set.range v) {j : X₀ → X}
    (hj : ContMDiff I I 1 j) (hj' : ∀ p, Function.Injective (mfderiv I I j p))
    (hp : ∀ x, I.IsInteriorPoint x → o₀.PreservesAt o j x)
    (hreal : ∀ (x : P.Space) (y : T.complex.stdRealization),
      (∀ i, (y : Fin T.numVertices → ℝ) i = x.1 (v i)) → T.toHomeomorph y = j (realise h₀ x))
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hsP : s.image v ∈ P.faces) :
    (∃ G : (Fin T.numVertices → ℝ) → X,
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        G y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 G (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I G (closedFace s) y L →
        ∀ v : Fin T.numVertices → ℝ, (∀ a, a ∉ s → v a = 0) → ∑ a, v a = 0 →
          L v = 0 → v = 0) ∧
    ∀ a : Fin (d + 2) → Fin T.numVertices, StrictMono (v ∘ a) → univ.image a = s →
      HasSimplexSign T o a (R.orient (univ.image (v ∘ a))) := by
  classical
  obtain ⟨hcl, hw, hfaces, hrange, hsign⟩ := id h₀
  have hwP : ∀ a, {w a} ∈ P.faces := fun a => by
    have := (hfaces {a}).1 (T₀.singleton_mem a)
    rwa [image_singleton] at this
  have hg : ∀ a, ∃ b, v b = w a := fun a =>
    hr _ (k.mem_faces (hwP a)) (mem_singleton_self _)
  choose g hg using hg
  have hgi : Function.Injective g := fun a b h => hw (by rw [← hg, ← hg, h])
  have hgv : ∀ t : Finset (Fin T₀.numVertices), (t.image g).image v = t.image w := fun t => by
    rw [image_image]
    exact image_congr fun a _ => hg a
  have hmem : ∀ t ∈ T₀.faces, t.image g ∈ T.faces := fun t ht =>
    (hT _).2 (hgv t ▸ k.mem_faces ((hfaces t).1 ht))
  have happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (g a) = (y : Fin T₀.numVertices → ℝ) a) →
        T.toHomeomorph y' = j (T₀.toHomeomorph y) := fun y y' hy => by
    obtain ⟨x, hx⟩ := (realise h₀).surjective (T₀.toHomeomorph y)
    have hxy : ∀ a, y.1 a = x.1 (w a) := fun a => by
      rw [realise_eq h₀ x ⟨_, FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation h₀ x⟩
        fun _ => rfl] at hx
      exact (congrFun (congrArg Subtype.val (T₀.toHomeomorph.injective hx)) a).symm
    rw [← hx]
    refine hreal x y' fun i => ?_
    rw [TriangulationB.eq_extend_of_comp_eq hgi y y' hy]
    by_cases hi : ∃ a, g a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [hgi.extend_apply, hxy, hg]
    · rw [Function.extend_apply' _ _ _ hi, FieldTheoryResults.RTDefect.eq_zero_of_notMem_range h₀ x]
      · rfl
      · rintro ⟨a, ha⟩
        exact hi ⟨a, hv ((hg a).trans ha)⟩
  obtain ⟨t, ht⟩ := exists_image_eq hrange hsP
  have htf : t ∈ T₀.faces := (hfaces t).2 (ht ▸ hsP)
  obtain rfl : t.image g = s := image_injective hv ((hgv t).trans ht)
  refine ⟨TriangulationB.exists_classFun_of_piece hgi hj hj' happly hcl htf, fun a ha has => ?_⟩
  have hex : ∀ i, ∃ b, g b = a i := fun i => by
    obtain ⟨b, -, hb⟩ := mem_image.1 (has.subset (mem_image_of_mem a (mem_univ i)))
    exact ⟨b, hb⟩
  choose b hb using hex
  obtain rfl : a = g ∘ b := funext fun i => (hb i).symm
  have hvb : v ∘ g ∘ b = w ∘ b := funext fun i => hg (b i)
  have hbt : univ.image b = t := image_injective hgi (by rw [image_image]; exact has)
  have hbP : univ.image (w ∘ b) ∈ P.faces := by
    rw [← image_image, hbt]
    exact (hfaces t).1 htf
  rw [hvb] at ha ⊢
  rw [k.orient_eq _ (isTop_of_card hd hbP (by
    rw [card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]))]
  exact hasSimplexSign_of_piece hgi hmem happly (hj.mdifferentiable one_ne_zero) hp
    (hsign b ha (hbt ▸ htf))

/-- **Realisations of two pieces.**  If two realised manifolds cover a third one, immersed in it
with their orientations, and meet in the points that their complexes have in common, then the
union of the complexes is realised. -/
theorem exists_isRealisation_of_cover [T2Space X] {Q : StratifiedComplex L c} (hd : d + 1 + c = n)
    (k₁ : Sub P R) (k₂ : Sub Q R) (hR : R.faces ⊆ P.faces ∪ Q.faces) {X₁ : Type}
    [TopologicalSpace X₁] [ChartedSpace H X₁] [IsManifold I 1 X₁] {o₁ : Manifold.Orientation I X₁}
    {T₀ : TriangulationB X₀} {w₀ : Fin T₀.numVertices → ℕ} (h₀ : IsRealisation P T₀ w₀ o₀ (d + 1))
    {T₁ : TriangulationB X₁} {w₁ : Fin T₁.numVertices → ℕ} (h₁ : IsRealisation Q T₁ w₁ o₁ (d + 1))
    {j₀ : X₀ → X} {j₁ : X₁ → X} (hj₀ : ContMDiff I I 1 j₀)
    (hj₀' : ∀ p, Function.Injective (mfderiv I I j₀ p))
    (hp₀ : ∀ x, I.IsInteriorPoint x → o₀.PreservesAt o j₀ x) (hj₁ : ContMDiff I I 1 j₁)
    (hj₁' : ∀ p, Function.Injective (mfderiv I I j₁ p))
    (hp₁ : ∀ x, I.IsInteriorPoint x → o₁.PreservesAt o j₁ x) (hi₀ : Function.Injective j₀)
    (hi₁ : Function.Injective j₁) (hcov : Set.range j₀ ∪ Set.range j₁ = Set.univ)
    (hmeet : ∀ x y, j₀ (realise h₀ x) = j₁ (realise h₁ y) ↔ x.1 = y.1) :
    ∃ (T : TriangulationB X) (v : Fin T.numVertices → ℕ) (h : IsRealisation R T v o (d + 1)),
      (∀ x, realise h (k₁.point x) = j₀ (realise h₀ x)) ∧
        ∀ y, realise h (k₂.point y) = j₁ (realise h₁ y) := by
  classical
  obtain ⟨m, K, v, φ, hv, hV, hK, hφ⟩ := exists_spaceComplex R
  have hex : ∀ z : R.Space, ∃ p : X, (∀ x, k₁.point x = z → p = j₀ (realise h₀ x)) ∧
      ∀ y, k₂.point y = z → p = j₁ (realise h₁ y) := fun z => by
    rcases exists_point_of_cover k₁ k₂ hR z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, fun x' hx => by rw [k₁.injective_point hx],
        fun y hy => (hmeet x y).2 (congrArg Subtype.val hy).symm⟩
    · exact ⟨_, fun x hx => ((hmeet x y).2 (congrArg Subtype.val hx)).symm,
        fun y' hy => by rw [k₂.injective_point hy]⟩
  choose F hF₀ hF₁ using hex
  replace hF₀ : ∀ x, F (k₁.point x) = j₀ (realise h₀ x) := fun x => hF₀ _ x rfl
  replace hF₁ : ∀ y, F (k₂.point y) = j₁ (realise h₁ y) := fun y => hF₁ _ y rfl
  have hq : Topology.IsQuotientMap (Sum.elim k₁.point k₂.point) := by
    have hc := k₁.continuous_point.sumElim k₂.continuous_point
    refine hc.isClosedMap.isQuotientMap hc fun z => ?_
    rcases exists_point_of_cover k₁ k₂ hR z with ⟨x, hx⟩ | ⟨y, hy⟩
    exacts [⟨Sum.inl x, hx⟩, ⟨Sum.inr y, hy⟩]
  have hFc : Continuous F := hq.continuous_iff.2 <| continuous_sum_dom.2
    ⟨(hj₀.continuous.comp (realise h₀).continuous).congr fun x => (hF₀ x).symm,
      (hj₁.continuous.comp (realise h₁).continuous).congr fun y => (hF₁ y).symm⟩
  have hFb : Function.Bijective F := by
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · rcases exists_point_of_cover k₁ k₂ hR z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
        rcases exists_point_of_cover k₁ k₂ hR z' with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · rw [hF₀, hF₀] at h
        rw [(realise h₀).injective (hi₀ h)]
      · rw [hF₀, hF₁] at h
        exact Subtype.ext ((hmeet _ _).1 h)
      · rw [hF₀, hF₁] at h
        exact Subtype.ext ((hmeet _ _).1 h.symm).symm
      · rw [hF₁, hF₁] at h
        rw [(realise h₁).injective (hi₁ h)]
    · rcases hcov.ge (Set.mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨x, rfl⟩ := (realise h₀).surjective q
        exact ⟨_, hF₀ x⟩
      · obtain ⟨y, rfl⟩ := (realise h₁).surjective q
        exact ⟨_, hF₁ y⟩
  let Φ : R.Space ≃ₜ X := hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)
  let T : TriangulationB X := TriangulationB.ofHomeomorph K (φ.symm.trans Φ)
  have hr : ∀ t ∈ R.faces, (t : Set ℕ) ⊆ Set.range v := fun t ht p hp => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (hV.ge (subset_vertexFinset ht hp))
    exact ⟨i, hi⟩
  have hreal : ∀ (z : R.Space) (y : T.complex.stdRealization),
      (∀ i, (y : Fin T.numVertices → ℝ) i = z.1 (v i)) → T.toHomeomorph y = F z := fun z y hy => by
    show F (φ.symm y) = F z
    rw [show y = φ z from Subtype.ext (funext fun i => (hy i).trans (hφ z i).symm),
      φ.symm_apply_apply]
  have hp0 := fun (s : Finset (Fin T.numVertices)) => isRealisation_part (T := T) (s := s) hd k₁ h₀
    hv.injective hK hr hj₀ hj₀' hp₀ fun x y hy => (hreal (k₁.point x) y hy).trans (hF₀ x)
  have hp1 := fun (s : Finset (Fin T.numVertices)) => isRealisation_part (T := T) (s := s) hd k₂ h₁
    hv.injective hK hr hj₁ hj₁' hp₁ fun x y hy => (hreal (k₂.point x) y hy).trans (hF₁ x)
  have h : IsRealisation R T v o (d + 1) := by
    refine ⟨⟨le_rfl, fun s hs => ?_⟩, hv.injective, hK, hr, fun a ha hs => ?_⟩
    · rcases hR ((hK s).1 hs) with h | h
      exacts [(hp0 s hs h).1, (hp1 s hs h).1]
    · rcases hR ((hK _).1 hs) with h | h
      exacts [(hp0 _ hs h).2 a ha rfl, (hp1 _ hs h).2 a ha rfl]
  have hh : ∀ z, realise h z = F z := fun z =>
    (realise_eq h z (φ z) (hφ z)).trans (hreal z (φ z) (hφ z))
  exact ⟨T, v, h, fun x => (hh _).trans (hF₀ x), fun y => (hh _).trans (hF₁ y)⟩

/-- A complex with its vertices renamed is realised, every point at its place. -/
theorem exists_isRealisation_map {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
    (h : IsRealisation P T v o d) (hd : d + c = n) {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ)
      (h' : IsRealisation (P.map f) T' v' o d), ∀ (x : P.Space) (y : (P.map f).Space),
        y.1 = markPoint f P.vertexFinset x.1 → realise h' y = realise h x := by
  obtain ⟨e, he⟩ := exists_iso_map P hf
  let g : ℕ → ℕ → ℝ := fun p => Pi.single (Function.invFunOn f P.vertices p) 1
  have hg : ∀ y, (e.symm.toHomeomorph y).1 = evalAt (P.map f) g y := fun y => by
    obtain ⟨x, rfl⟩ := e.toHomeomorph.surjective y
    rw [show e.toHomeomorph x = pushPoint hf x from Subtype.ext (he x), evalAt_pushPoint hf,
      show pushPoint hf x = e.toHomeomorph x from Subtype.ext (he x).symm]
    refine (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply x)).trans (funext fun p => ?_)
    simp only [evalAt, g, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [sum_congr rfl fun v hv => by
      rw [hf.leftInvOn_invFunOn (mem_vertexFinset.1 hv), Pi.single_apply, mul_ite, mul_one,
        mul_zero], sum_ite_eq]
    split_ifs with hp
    exacts [rfl, x.2.2.1 p hp]
  obtain ⟨T', v', h', hh⟩ := exists_isRealisation_of_linear h hd e.symm hg
  refine ⟨T', v', h', fun x y hy => (hh y).trans (congrArg _ ?_)⟩
  rw [show y = e.toHomeomorph x from Subtype.ext (hy.trans (he x).symm)]
  exact e.toHomeomorph.symm_apply_apply x

end FurtherTheory.RTDefect

end
