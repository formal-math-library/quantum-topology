import Canon.Lemmas.FurtherTheorems.TangleCobordism.MorseMap

/-!
# The map of a saddle of a tangle and of its closure

## Main results

* `FurtherTheorems.TangleCobordism.nodup_map_snd_arcs`: a mark is the end of one arc at most.
* `FurtherTheorems.TangleCobordism.MatchesInside.isSaddleMap_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isSaddleMap_of_extends`: the maps inside and of the
  closed diagrams.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section Arcs

variable {a b : ℕ} {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)

/-- The marks at which the arcs on a segment end. -/
theorem mem_tail_arcMarks {e : {d : D.Dart // o.out d = true}} {y : m.Mark o}
    (h : y ∈ (m.arcMarks o e).tail) :
    (∃ p, D.edge e.1 = Sum.inr p ∧ y = m.boundaryMark o p) ∨ ∃ r, y = m.arcMark o e r := by
  rcases (mem_arcMarks_iff m o e y).1 (List.mem_of_mem_tail h) with ⟨p, hp, rfl⟩ | h' | h'
  · obtain ⟨e, he⟩ := e
    subst hp
    have h₁ := nodup_arcMarks m o ⟨_, he⟩
    rw [← List.cons_head_tail (m.arcMarks_ne_nil o ⟨_, he⟩), List.nodup_cons] at h₁
    exact absurd h (m.firstMark_of_boundary o p he ▸ h₁.1)
  · exact .inr h'
  · exact .inl h'

/-- A mark is the end of one arc at most. -/
theorem nodup_map_snd_arcs : ((m.arcs o).map Prod.snd).Nodup := by
  have h1 : ∀ d, ((m.arcsAt o d).map Prod.snd).Nodup ∧ ∀ y ∈ (m.arcsAt o d).map Prod.snd,
      (∃ p, D.edge d = Sum.inr p ∧ y = m.boundaryMark o p) ∨ ∃ hd r, y = m.arcMark o ⟨d, hd⟩ r := by
    intro d
    unfold Marking.arcsAt
    split
    · next hd =>
      rw [List.map_snd_zip (by simp)]
      refine ⟨(List.tail_sublist _).nodup (nodup_arcMarks m o _), fun y hy => ?_⟩
      rcases mem_tail_arcMarks m o hy with h | ⟨r, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hd, r, h⟩
    · simp
  show (List.map Prod.snd (_ ++ _)).Nodup
  rw [List.map_append, List.map_flatMap, List.map_flatten, List.nodup_append,
    List.nodup_flatMap, List.nodup_flatten]
  refine ⟨⟨fun d _ => (h1 d).1, (LinkMarking.nodup_darts _).imp fun {d d'} hne => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y hy hy'
    rcases (h1 d).2 y hy with ⟨p, hp, rfl⟩ | ⟨hd, r, rfl⟩ <;>
      rcases (h1 d').2 _ hy' with ⟨p', hp', h⟩ | ⟨hd', r', h⟩
    · exact hne (Function.Involutive.injective D.edge_edge
        (hp.trans ((congrArg Sum.inr (Sum.inl.inj h)).trans hp'.symm)))
    · simp [Marking.boundaryMark, Marking.arcMark] at h
    · simp [Marking.boundaryMark, Marking.arcMark] at h
    · exact hne (congrArg (fun y => y.1.1) (Sum.inl.inj (Sum.inr.inj h)))
  · intro L hL
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    rw [Marking.loopArcs, List.map_ofFn, List.nodup_ofFn]
    exact fun r r' h => by simpa [Marking.loopMark] using h
  · rw [List.map_ofFn, List.pairwise_ofFn]
    intro l l' hl x hx hx'
    simp only [Function.comp_apply, Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hx hx'
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', h⟩ := hx'
    exact hl.ne (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj h))).symm
  · intro x hx y hy
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hx
    obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    simp only [Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hy
    obtain ⟨r', rfl⟩ := hy
    rcases (h1 d).2 x hd with ⟨p, -, rfl⟩ | ⟨_, r, rfl⟩ <;>
      simp [Marking.arcMark, Marking.loopMark, Marking.boundaryMark]

end Arcs

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}

/-- The last mark of an arc determines it. -/
theorem arcs_get_snd_injective (D : MarkedCode ε) :
    Function.Injective fun j => (D.arcs.get j).2 := by
  intro j j' h
  have h₁ := List.nodup_iff_injective_get.1 (nodup_map_snd_arcs D.marking D.orientation)
  have h₂ : Fin.cast (List.length_map (as := D.arcs) Prod.snd).symm j =
      Fin.cast (List.length_map (as := D.arcs) Prod.snd).symm j' := h₁ (by simpa using h)
  simpa using h₂

/-- The first mark of an arc determines it. -/
theorem arcs_get_fst_injective (D : MarkedCode ε) :
    Function.Injective fun j => (D.arcs.get j).1 := by
  intro j j' h
  have h₁ := List.nodup_iff_injective_get.1 (nodup_map_fst_arcs D.marking D.orientation)
  have h₂ : Fin.cast (List.length_map (as := D.arcs) Prod.fst).symm j =
      Fin.cast (List.length_map (as := D.arcs) Prod.fst).symm j' := h₁ (by simpa using h)
  simpa using h₂

namespace MatchesInside

variable {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'} {R : D₁.Mark → D₁'.Mark → Prop}
  {S : D₁.Position → D₁'.Position → Prop} {P : m.Position ≃. m'.Position}
  {τ : m.MarkVar ≃. m'.MarkVar}

/-- An arc of the second union that is matched with nothing is an arc inside, with its end marks. -/
theorem exists_arc_marks (h : MatchesInside c c' R S P τ) {i : Fin m'.linkArcs.length}
    (hi : P.symm (.inr (.inl i)) = none) :
    ∃ j, c'.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i) ∧
      m'.linkArcs.get i = (c'.mark₁ (D₁'.arcs.get j).1, c'.mark₁ (D₁'.arcs.get j).2) := by
  obtain ⟨j, hj⟩ := h.exists_arc hi
  obtain ⟨i', hi', he⟩ := c'.exists_linkArc j
  obtain rfl := Sum.inl.inj (Sum.inr.inj (hj.symm.trans hi'))
  exact ⟨j, hj, he⟩

/-- The part of the map of a saddle is that of the tangle. -/
theorem isSaddleMap_inside (h : MatchesInside c c' R S P τ)
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ [])
    (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ []) {γ₀ : MirrorIndex n D₀}
    (h₀ : ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r)) {r : MvPolynomial (Fin 4) ℚ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : DiscMatching.IsSaddleMap ⟨m, m', P, τ⟩ n r f) :
    TangleMovie.IsSaddleMap R n r (c.inside c' γ₀ f) := by
  obtain ⟨-, i₁, i₂, i₁', i₂', x, x', k, hk, hi, hi', hn₁, hn₂, hn₁', hn₂', hx, hx₁, hx₂, hx₁',
    hx₂', hf⟩ := hf
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨j₁, hj₁, he₁⟩ := h.symm.exists_arc_marks hn₁
  obtain ⟨j₂, hj₂, he₂⟩ := h.symm.exists_arc_marks hn₂
  obtain ⟨j₁', hj₁', he₁'⟩ := h.exists_arc_marks hn₁'
  obtain ⟨j₂', hj₂', he₂'⟩ := h.exists_arc_marks hn₂'
  replace hx₁ := Prod.mk.inj (hx₁.symm.trans he₁)
  replace hx₂ := Prod.mk.inj (hx₂.symm.trans he₂)
  replace hx₁' := Prod.mk.inj (hx₁'.symm.trans he₁')
  replace hx₂' := Prod.mk.inj (hx₂'.symm.trans he₂')
  let y : Fin 4 → D₁.Mark :=
    ![(D₁.arcs.get j₁).2, (D₁.arcs.get j₂).1, (D₁.arcs.get j₂).2, (D₁.arcs.get j₁).1]
  let y' : Fin 4 → D₁'.Mark :=
    ![(D₁'.arcs.get j₁').2, (D₁'.arcs.get j₁').1, (D₁'.arcs.get j₂').2, (D₁'.arcs.get j₂').1]
  obtain rfl : c.mark₁ ∘ y = x := funext fun i => by
    fin_cases i
    exacts [hx₁.2.symm, hx₂.1.symm, hx₂.2.symm, hx₁.1.symm]
  obtain rfl : c'.mark₁ ∘ y' = x' := funext fun i => by
    fin_cases i
    exacts [hx₁'.2.symm, hx₁'.1.symm, hx₂'.2.symm, hx₂'.1.symm]
  refine ⟨j₁, j₂, j₁', j₂', y, y', ((s * s' : ℤ) : ℚ) * k, sign_mul_eq hs hs' hk, ?_, ?_,
    fun i => (h.mark₁ _ _).1 (hx i), rfl, rfl, rfl, rfl, fun γ₁ γ₁' hγ₁ hγ₁' => ?_⟩
  · rintro rfl
    exact hi (Sum.inl.inj (Sum.inr.inj (hj₁.symm.trans hj₂)))
  · rintro rfl
    exact hi' (Sum.inl.inj (Sum.inr.inj (hj₁'.symm.trans hj₂')))
  · obtain ⟨γ, hγ⟩ := exists_isBase c h₀ hγ₁
    obtain ⟨γ', hγ'⟩ := exists_isBase c' h₀ hγ₁'
    have e₁ := hb γ γ₁ hγ hγ₁ 1
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₁ e₂
    have key : ∀ {V : D₁.Chain n} {W : D₁'.Chain n},
        s • f (c.glue γ₀ 1 V) = s' • k • c'.glue γ₀ 1 W →
          c.inside c' γ₀ f V = (((s * s' : ℤ) : ℚ) * k) • W := by
      intro V W e
      have e' := congrArg (c'.part γ₀) e
      rw [map_zsmul, map_zsmul, map_smul, ClosureDatum.part_glue_one, smul_comm s'] at e'
      exact eq_smul_of_smul_eq hs e'
    have e := hf γ γ' hγ hγ'
    simp only [e₁, e₂, map_zsmul, ClosureDatum.arcUp_glue hj₁, ClosureDatum.arcUp_glue hj₂,
      ClosureDatum.arcUp_glue hj₁', ClosureDatum.arcUp_glue hj₂', ← rename_rename, smul_comm _ s',
      ClosureDatum.rename_smul_glue', ← smul_add, ← map_add] at e
    exact ⟨key e.1, key e.2.1, key e.2.2.1, key e.2.2.2⟩

/-- Related marks determine each other. -/
theorem rel_right_unique (h : MatchesInside c c' R S P τ) {x : D₁.Mark} {y z : D₁'.Mark}
    (hy : R x y) (hz : R x z) : y = z :=
  c'.mark₁_injective (Option.mem_unique ((h.mark₁ _ _).2 hy) ((h.mark₁ _ _).2 hz))

/-- No factor has the first mark of an arc and the last mark of another one as its ends. -/
theorem ends_ne_pair (D : MarkedCode ε) {j j' : Fin D.arcs.length} (hj : j ≠ j')
    (r : D.Position) : D.ends r ≠ [(D.arcs.get j).1, (D.arcs.get j').2] := by
  intro e
  obtain r | l | r := r
  · simp [MarkedCode.ends] at e
  · have e' := List.cons_eq_cons.1 e
    exact hj ((arcs_get_fst_injective D e'.1).symm.trans
      (arcs_get_snd_injective D (List.cons_eq_cons.1 e'.2).1))
  · simp [MarkedCode.ends] at e

/-- An arc inside is matched with nothing if the marks related to its ends belong to two arcs. -/
theorem arc_eq_none (h : MatchesInside c c' R (AreOutside R) P τ) {i : Fin m.linkArcs.length}
    {j : Fin D₁.arcs.length} (hi : c.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i))
    {l l' : Fin D₁'.arcs.length} (hl : l ≠ l') (h₁ : R (D₁.arcs.get j).1 (D₁'.arcs.get l).1)
    (h₂ : R (D₁.arcs.get j).2 (D₁'.arcs.get l').2) : P (.inr (.inl i)) = none := by
  refine hi ▸ h.symm.factor_eq_none fun s hs => ends_ne_pair D₁' hl s ?_
  have hs' : List.Forall₂ R [(D₁.arcs.get j).1, (D₁.arcs.get j).2] (D₁'.ends s) := hs.2
  obtain ⟨x, k, hx, hk, e⟩ := List.forall₂_cons_left_iff.1 hs'
  obtain ⟨y, l, hy, hl, rfl⟩ := List.forall₂_cons_left_iff.1 hk
  obtain rfl := List.forall₂_nil_left_iff.1 hl
  rw [e, h.rel_right_unique hx h₁, h.rel_right_unique hy h₂]

/-- Signs moved from one side of an equation to the other. -/
theorem smul_smul_eq {M : Type} [AddCommGroup M] [Module ℚ M] {s s' : ℤ} (hs' : s' * s' = 1)
    (k : ℚ) (v : M) : s • k • v = s' • (((s * s' : ℤ) : ℚ) * k) • v := by
  rw [← Int.cast_smul_eq_zsmul ℚ s, ← Int.cast_smul_eq_zsmul ℚ s', smul_smul, smul_smul]
  congr 1
  have e : (s' : ℚ) * s' = 1 := mod_cast hs'
  push_cast
  linear_combination -(s : ℚ) * k * e

/-- The extension of the map of a saddle is that of the closures. -/
theorem isSaddleMap_of_extends (h : MatchesInside c c' R (AreOutside R) P τ)
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ [])
    (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ []) {r : MvPolynomial (Fin 4) ℚ}
    {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hl : DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n 1 0 f)
    (hg : TangleMovie.IsSaddleMap R n r g) : DiscMatching.IsSaddleMap ⟨m, m', P, τ⟩ n r f := by
  obtain ⟨j₁, j₂, j₁', j₂', y, y', k, hk, hj, hj', hR, hy₁, hy₂, hy₁', hy₂', hg⟩ := hg
  obtain ⟨γ₀, h₀⟩ := (existsUnique_mirrorBase (n := n) hD₀).exists
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨i₁, hi₁, he₁⟩ := c.exists_linkArc j₁
  obtain ⟨i₂, hi₂, he₂⟩ := c.exists_linkArc j₂
  obtain ⟨i₁', hi₁', he₁'⟩ := c'.exists_linkArc j₁'
  obtain ⟨i₂', hi₂', he₂'⟩ := c'.exists_linkArc j₂'
  have h' : MatchesInside c' c (flip R) (AreOutside (flip R)) P.symm τ.symm :=
    areOutside_flip ▸ h.symm
  have hR₀ := hR 0
  have hR₁ := hR 1
  have hR₂ := hR 2
  have hR₃ := hR 3
  refine ⟨hl, i₁, i₂, i₁', i₂', c.mark₁ ∘ y, c'.mark₁ ∘ y', ((s * s' : ℤ) : ℚ) * k,
    sign_mul_eq hs hs' hk, ?_, ?_, h.arc_eq_none hi₁ hj'.symm ?_ ?_, h.arc_eq_none hi₂ hj' ?_ ?_,
    h'.arc_eq_none hi₁' hj.symm ?_ ?_, h'.arc_eq_none hi₂' hj ?_ ?_,
    fun i => (h.mark₁ _ _).2 (hR i), by rw [he₁, hy₁]; rfl, by rw [he₂, hy₂]; rfl,
    by rw [he₁', hy₁']; rfl, by rw [he₂', hy₂']; rfl, fun γ γ' hγ hγ' => ?_⟩
  · rintro rfl
    exact hj
      (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (c.factor.symm.injective (hi₁.trans hi₂.symm)))))
  · rintro rfl
    exact hj'
      (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (c'.factor.symm.injective (hi₁'.trans hi₂'.symm)))))
  · rwa [hy₁, hy₂']
  · rwa [hy₁, hy₁']
  · rwa [hy₂, hy₁']
  · rwa [hy₂, hy₂']
  · rwa [hy₁', hy₂]
  · rwa [hy₁', hy₁]
  · rwa [hy₂', hy₁]
  · rwa [hy₂', hy₂]
  · obtain ⟨γ₁, hγ₁⟩ := exists_isBase_tangle (n := n) hD₁
    obtain ⟨γ₁', hγ₁'⟩ := exists_isBase_tangle (n := n) hD₁'
    have e₁ := hb γ γ₁ hγ hγ₁ 1
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₁ e₂
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hg γ₁ γ₁' hγ₁ hγ₁'
    have hf' : ∀ v, f (c.glue γ₀ 1 v) = c'.glue γ₀ 1 (g v) := hf γ₀ 1
    simp only [e₁, e₂, map_zsmul, ClosureDatum.arcUp_glue hi₁, ClosureDatum.arcUp_glue hi₂,
      ClosureDatum.arcUp_glue hi₁', ClosureDatum.arcUp_glue hi₂', ← rename_rename, smul_comm _ s',
      ClosureDatum.rename_smul_glue', ← smul_add, ← map_add, hf', g₁, g₂, g₃, g₄, map_smul]
    exact ⟨smul_smul_eq hs' k _, smul_smul_eq hs' k _, smul_smul_eq hs' k _, smul_smul_eq hs' k _⟩

end MatchesInside

end FurtherTheorems.TangleCobordism
