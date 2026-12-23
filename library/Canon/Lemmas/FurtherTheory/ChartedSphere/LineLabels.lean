/-
The surfaces around a line of a decorated sphere are those of its label.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereModels
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.GermTransport
import Canon.Lemmas.FurtherTheory.ChartedSphere.LinearChart
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold

/-!
# Lines on decorated spheres

A decorated surface is modelled on the defect data at every point. So where a sphere between two
diagrams shows a line, the surfaces that are drawn around it are the ones to which its label is
folded, whatever the generators are and however they are drawn.

## Main results

* `FurtherTheory.ChartedSphere.fold_eq_of_isModelledAt`
* `FurtherTheory.ChartedSphere.fold_eq_of_isFanGerm`
* `FurtherTheory.ChartedSphere.fold_eq_of_sphere`
-/

open Set Filter Topology

noncomputable section

universe u

namespace FurtherTheory.ChartedSphere

open DefectTQFT StratifiedComplex

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}

/-- At a modelled point of a line the word of the link, seen with the orientation of the line, is the
folding word of the label. -/
theorem fold_eq_of_isModelledAt {P : StratifiedComplex D.Label 1} {v : ℕ} {X : D.Label 1}
    (hmod : IsModelledAt D.adjacency P v) (hv : P.label {v} = some ⟨1, X⟩)
    {C : CyclicOrder (P.link v)} (h : C.IsColoured A.source A.target) {a : D.Label 3}
    (ha : (P.link v).label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, a⟩) :
    A.fold X = if C.word = [] then .inl a else .inr
      ↑(if P.orient {v} = 1 then (C.word.map fun p => (p.1, -p.2)).reverse else C.word) := by
  obtain ⟨x, o, hx, -, hmod⟩ := hmod
  obtain rfl : x = ⟨1, X⟩ := Option.some_inj.1 (hx.symm.trans hv)
  obtain ⟨h1, -⟩ | ⟨i, y, ε, S, hxy, hS, h4, h5, -, ⟨e⟩⟩ := hmod
  · exact absurd (show (1 : Fin 4) = Fin.last 3 from h1) (by decide)
  obtain rfl : i = 1 := Fin.castSucc_injective _ (congrArg Sigma.fst hxy).symm
  obtain rfl : y = X := (eq_of_heq (Sigma.mk.inj hxy).2).symm
  obtain rfl := h5 one_pos
  obtain ⟨em, -⟩ := exists_iso_map S (f := (2 * · + 1)) fun a _ b _ h => by simpa using h
  have hmap : Equivalent (StratifiedComplex.joinSphere 2 ⟨1, y⟩ (-1) S) S :=
    (joinSphere_line_eq_map y S).symm ▸ ⟨em.symm⟩
  rw [← (h4 rfl), mul_one]
  rcases Int.units_eq_one_or o with rfl | rfl
  · -- the loop is run through against the orientation of the link
    have hc : Class.mk (P.link v).reverse = D.adjacency 1 y 1 :=
      (class_mk_eq_mk_iff.2 (equivalence_equivalent.trans
        ⟨reverse_joinSphere 2 (⟨1, y⟩ : Σ i, D.Label i) 1 S ▸ e.reverse⟩ hmap)).trans hS
    obtain ⟨hne, hnil⟩ := DefectFold.fold_eq_word A y hc C.reverse (C.isColoured_reverse h)
    rw [C.word_reverse] at hne hnil
    rw [if_pos rfl]
    split_ifs with hw
    · refine hnil a (by simp [hw]) ?_
      have hN := C.size_pos
      change (P.link v).label {C.vertex (C.backwards (C.size - 1)),
        C.vertex (C.backwards C.size)} = _
      rw [C.vertex_backwards (show C.size - 1 < C.size by omega), Nat.sub_self,
        C.vertex_eq_iff.2 (show C.backwards C.size % C.size = (C.size - 1) % C.size by
          simp [CyclicOrder.backwards, Nat.mul_succ, Nat.mul_comm (C.size - 1) C.size]),
        Finset.pair_comm,
        show C.vertex 0 = C.vertex C.size by rw [← C.periodic 0, Nat.zero_add]]
      exact ha
    · exact hne (by simpa using hw)
  · have hc : Class.mk (P.link v) = D.adjacency 1 y 1 :=
      (class_mk_eq_mk_iff.2 (equivalence_equivalent.trans ⟨e⟩ hmap)).trans hS
    obtain ⟨hne, hnil⟩ := DefectFold.fold_eq_word A y hc C h
    rw [if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
    split_ifs with hw
    exacts [hnil _ hw ha, hne hw]

/-- A point of a complex of surfaces that is drawn on a line is a vertex, with the sign that the line
has for the normal vectors. -/
theorem exists_vertex_of_line {L : Fin 4 → Type u} {P : StratifiedComplex L 1}
    {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : P.PictureIso S μ n) (x : P.Space) {X : L 1} {σ : ℤˣ}
    (hx : μ (φ.toHomeomorph x).1 = .line X σ) :
    ∃ v, x.1 = Pi.single v 1 ∧ P.label {v} = some ⟨1, X⟩ ∧
      0 < ((P.orient {v} : ℤ) : ℝ) * (Mark.line X σ).orientValue (n (φ.toHomeomorph x).1) := by
  have hl : P.label (P.support x.1) = some ⟨1, X⟩ := (φ.labelAt_eq x).trans (by rw [hx]; rfl)
  have hpos := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
  have hle : (P.support x.1).card + 1 ≤ 1 + 1 := P.card_le hl
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (P.support x.1).card = 1 by omega)
  have h := orient_support φ x (by rw [hx]; rfl)
  rw [hv] at hl h
  rw [hx] at h
  refine ⟨v, funext fun u => ?_, hl, h⟩
  rcases eq_or_ne u v with rfl | hu
  · have h1 := sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl
    rwa [hv, Finset.sum_singleton, ← Pi.single_eq_same (M := fun _ => ℝ) u 1] at h1
  · rw [Pi.single_eq_of_ne hu]
    exact eq_zero_of_support_subset x hv.le (by simpa using hu)

/-- A decorated object with a chart on a picture on the boundary of the cube that shows a line on
the top, between the words `U` of the surfaces before it and `Lo` of those after it: its label is
folded to the word that is met around it. -/
theorem fold_eq_of_isFanGerm {N : DefectObj D} {μ : (Fin 3 → ℝ) → Mark D.Label}
    (ψ : N.complex.PictureIso cubeBoundary μ fun q => [cubeOutward q]) {p : Fin 3 → ℝ}
    (hp : p ∈ cubeBoundary) (hp2 : p 2 = 1) {X : D.Label 1} {σ : ℤˣ} (hμ : μ p = .line X σ)
    {F : ℝ × ℝ → Mark D.Label} {s₀ e₀ : D.Label 3} {U Lo : List (D.Label 2 × ℤˣ)}
    (hF : IsFanGerm A F s₀ e₀ U Lo)
    (heq : ∀ᶠ q in 𝓝[cubeBoundary] p, μ q = F (starPlane p (q - p)))
    (h0 : cubeNormals p 0 ≠ 0 → U = [] ∧ Lo = []) :
    A.fold X = if fanLetters U Lo = [] then .inl s₀ else .inr
      ↑(if σ = 1 then fanLetters U Lo else fanLetters Lo U) := by
  classical
  obtain ⟨R, φ, g, hg⟩ := exists_linearChart ψ
  obtain ⟨e, he, -⟩ := existsUnique_iso φ ψ
  set x := φ.toHomeomorph.symm ⟨p, hp⟩
  have hx : φ.toHomeomorph x = ⟨p, hp⟩ := φ.toHomeomorph.apply_symm_apply _
  have hy : ψ.toHomeomorph (e.toHomeomorph x) = ⟨p, hp⟩ := (he x).trans hx
  obtain ⟨v, hxv, hv, ho⟩ := exists_vertex_of_line φ x (by rw [hx]; exact hμ)
  obtain ⟨w, hyw, hw, ho'⟩ := exists_vertex_of_line ψ (e.toHomeomorph x) (by rw [hy]; exact hμ)
  -- the sign of the vertex is that of the line
  have hsign : ∀ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * (Mark.line (L := D.Label) X σ).orientValue
      [cubeOutward p] → ε = σ := fun ε h => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
      first | rfl | norm_num [Mark.orientValue, cubeOutward, hp2] at h
  rw [hx] at ho
  rw [hy] at ho'
  replace ho := hsign _ ho
  replace ho' := hsign _ ho'
  have hvR : v ∈ R.vertices := mem_faces.2 (by rw [hv]; rfl)
  have hgv : g v = p := by
    have h := hg x
    have hs : R.support x.1 ⊆ {v} := fun u hu => by
      by_contra huv
      exact (ne_zero_iff_mem_support x u).2 hu
        (by rw [hxv, Pi.single_eq_of_ne (by simpa using huv)])
    rw [hx, evalAt_eq_sum R g x (s := {v}) (Finset.singleton_subset_iff.2
      (R.finite_vertices.mem_toFinset.2 hvR)) hs, Finset.sum_singleton, hxv, Pi.single_eq_same,
      one_smul] at h
    exact h.symm
  obtain ⟨E, -⟩ := e.exists_link_iso_germ hxv hyw
  have hmod : IsModelledAt D.adjacency R v :=
    (N.isModelled w (mem_faces.2 (by rw [hw]; rfl))).of_equivalent (hv.trans hw.symm)
      (fun _ => ho.trans ho'.symm) ⟨E⟩
  -- the link is the circle of the fan
  subst hgv
  obtain ⟨k, m, hU, hLo, hk, hm, hF⟩ := hF
  have hlim : Tendsto (fun q => starPlane (g v) (q - g v)) (𝓝[cubeBoundary] g v) (𝓝 0) :=
    (((starPlane (g v)).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).tendsto' (g v) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  have hgerm : ∀ᶠ q in 𝓝[cubeBoundary] g v, q ≠ g v →
      μ q = fanMark A s₀ e₀ U Lo k m (starPlane (g v) (q - g v)) := by
    filter_upwards [heq, hlim.eventually hF, eventually_exists_face, self_mem_nhdsWithin]
      with q h1 h2 ⟨i, hi, hqi⟩ hq hne
    rw [h1, h2 fun e => hne (eq_of_starPlane_eq hp hq.1 hp.1 ⟨i, hi, hqi⟩ ⟨i, hi, rfl⟩
      (by rw [e, sub_self, map_zero]))]
  have hstar := isPlanarStar_starPlane φ hg hvR
  obtain ⟨C, hC⟩ := hstar.exists_cyclicOrder
  obtain ⟨hcol, hword, hlast⟩ := hstar.isColoured_of_fan C hC
    (isChainFrom_fanLetters hU hLo) (strictMonoOn_fanAngle hk hm)
    (fun i _ => fanAngle_mem U.length Lo.length k m i)
    (fun x hx hu => labelAt_eq_of_germ φ hg hgerm hU hLo hm hx hu)
    (fun w hw y hy => orient_link_of_germ φ hg hvR hgerm h0 hU hLo hm hw hy)
  have hflip : ∀ U' Lo' : List (D.Label 2 × ℤˣ),
      ((fanLetters U' Lo').map fun p => (p.1, -p.2)).reverse = fanLetters Lo' U' :=
    fun U' Lo' => by simp [fanLetters, List.map_reverse, Function.comp_def]
  have hnil : fanLetters Lo U = [] ↔ fanLetters U Lo = [] := by simp [fanLetters, and_comm]
  rw [fold_eq_of_isModelledAt hmod hv hcol hlast, hword, hflip, hflip, ho, if_congr hnil rfl rfl]

/-- A generator that is drawn as a line on the top of a sphere has a label that is folded to the
surfaces meeting at it, or to the bulk around it if there are none, as a `LineLabel` has. -/
theorem fold_eq_of_sphere
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b} (s : Step G f g)
    (X : StepSequence G f g) {N : DefectObj D}
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X (.single s)) fun q => [cubeOutward q])
    {l : D.Label 1} {σ : ℤˣ} (hl : glyph s.gen = .line l σ) :
    s.src.MeetAt s.tgt l σ := by
  have hF := s.exists_isFanGerm glyph
  have hx : slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length ∈
    Ioo (0 : ℝ) 1 := spot_natCast_mem (by omega)
  have hg : s.drawing glyph (1 / 2)
      (slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length) =
        .line l σ := (if_pos ⟨rfl, rfl⟩).trans hl
  generalize slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length = x₀
    at hF hx hg
  have hn0 : cubeNormals ![x₀, 1 / 2, 1] 0 = 0 := by simp [cubeNormals, hx.1.ne', hx.2.ne]
  have hn1 : cubeNormals ![x₀, 1 / 2, 1] 1 = 0 := by norm_num [cubeNormals]
  have hn2 : cubeNormals ![x₀, 1 / 2, 1] 2 = 1 := if_pos rfl
  -- the top shows the step
  have htop : ∀ q : Fin 3 → ℝ, q 2 = 1 → q 1 < 1 →
      sphereMark glyph X (.single s) q = s.drawing glyph (1 - q 1) (q 0) := fun q h2 h1 => by
    simp [sphereMark, h2, StepSequence.single, StepSequence.drawing, StepSequence.drawingAt,
      StepSequence.gens, h1]
  have hμ : sphereMark glyph X (.single s) ![x₀, 1 / 2, 1] = .line l σ := by
    rw [htop _ rfl (by norm_num), ← hg]
    norm_num
  refine (fold_eq_of_isFanGerm ψ (p := ![x₀, 1 / 2, 1])
    ⟨fun i => by fin_cases i <;> norm_num [hx.1.le, hx.2.le], 2, .inr rfl⟩ rfl hμ hF ?_
    fun h => absurd hn0 h).trans ?_
  · filter_upwards [eventually_exists_face, nhdsWithin_le_nhds
      (((continuous_apply 1).tendsto _).eventually (eventually_lt_nhds
        (show (![x₀, 1 / 2, 1] : Fin 3 → ℝ) 1 < 1 by norm_num)))] with q ⟨i, hi, hqi⟩ hq
    obtain rfl : i = 2 := by fin_cases i <;> simp_all
    rw [htop q hqi hq, starPlane_apply hn0, hn1, hn2]
    congr 1
    · simp
      ring
    · simp
  · have key : ∀ w : SurfaceWord A.data s.start s.start,
        w.around = if w.letters = [] then .inl s.start else .inr ↑w.letters := fun w =>
      if_congr List.isEmpty_iff rfl rfl
    have hnil : ∀ U Lo : List (D.Label 2 × ℤˣ), fanLetters U Lo = [] ↔ fanLetters Lo U = [] :=
      fun U Lo => by simp [fanLetters, and_comm]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact (key (s.src.comp s.tgt.reverse)).symm
    · exact (if_congr (hnil _ _) rfl rfl).trans (key (s.tgt.comp s.src.reverse)).symm

end FurtherTheory.ChartedSphere

end
