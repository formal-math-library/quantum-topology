/-
All generated maps are realised as soon as the elementary ones are, in some frames.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorFrames
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTrace

/-!
# Trace quotients as state spaces from pieces

Let some frames be given for every word, any two of one word connected by a matrix that realises
the identity, with a cup and a cap on the frames of the empty word, and let every elementary map
below any letters be realised between some two frames.  Then every generated map is realised
between all frames of its words, and as the generated maps span and detect the trace quotient and
its dimension counts the colourings, the trace quotient is the state space at zero of every frame.

* `GlFoam.Vinyl.Placed`: a map below letters.
* `GlFoam.Vinyl.HasPieces`: the hypotheses.
* `GlFoam.Vinyl.HasPieces.exists_isRealised`: every generated map is realised.
* `GlFoam.Vinyl.HasPieces.exists_traceEquiv`: the isomorphism with the degrees.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {N k : ℕ} {v v' : List ℕ}

/-- Nothing happens below a letter when nothing happens. -/
theorem consMap_id {a : ℕ} (h : a + 1 < k) (v : List ℕ) :
    consMap h (LinearMap.id : bottSamelson k v →ₗ[Sides k] bottSamelson k v) = LinearMap.id :=
  LinearMap.ext fun m => (consEquiv v h).injective (by
    simp only [consMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply]
    exact thick.mk_fst_snd _)

/-- Maps below a letter compose. -/
theorem consMap_comp {a : ℕ} (h : a + 1 < k) {v'' : List ℕ}
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v')
    (g : bottSamelson k v' →ₗ[Sides k] bottSamelson k v'') :
    consMap h (g.comp f) = (consMap h g).comp (consMap h f) :=
  LinearMap.ext fun m => (consEquiv v'' h).injective (by
    simp only [consMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    obtain ⟨u, hu⟩ : ∃ u, thick.mk _ _ _ u = consEquiv v h m := ⟨_, thick.mk_fst_snd _⟩
    simp [← hu])

/-- The map below some letters. -/
inductive Placed (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') :
    ∀ {w w' : List ℕ}, (bottSamelson k w →ₗ[Sides k] bottSamelson k w') → Prop
  | here : Placed f f
  | cons {a : ℕ} (h : a + 1 < k) {w w' : List ℕ}
      {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'} : Placed f g → Placed f (consMap h g)

namespace Placed

variable {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'} {w w' : List ℕ}
  {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'}

/-- A placed generated map is generated. -/
theorem generated (hg : Placed f g) (hf : Generated k f) : Generated k g := by
  induction hg with
  | here => exact hf
  | cons h _ ih => exact ih.cons h

/-- Below more letters. -/
theorem of_cons {a : ℕ} {h : a + 1 < k} (hg : Placed (consMap h f) g) : Placed f g := by
  induction hg with
  | here => exact Placed.cons h .here
  | cons h' _ ih => exact ih.cons h'

/-- Only identities are the identity placed. -/
theorem of_id (hg : Placed (LinearMap.id : bottSamelson k v →ₗ[Sides k] bottSamelson k v) g)
    {P : ∀ {w w' : List ℕ}, (bottSamelson k w →ₗ[Sides k] bottSamelson k w') → Prop}
    (hP : ∀ u : List ℕ, (u = w ∨ u = w') →
      P (LinearMap.id : bottSamelson k u →ₗ[Sides k] bottSamelson k u)) : P g := by
  induction hg generalizing P with
  | here => exact hP _ (.inl rfl)
  | @cons a h w w' g _ ih =>
    refine ih (P := fun g => P (consMap h g)) fun u hu => ?_
    rw [consMap_id]
    exact hP (a :: u) (hu.imp (congrArg (a :: ·)) (congrArg (a :: ·)))

/-- A placed composite is a composite of placed maps. -/
theorem of_comp {v'' : List ℕ} {f' : bottSamelson k v' →ₗ[Sides k] bottSamelson k v''}
    {u u' : List ℕ} {q : bottSamelson k u →ₗ[Sides k] bottSamelson k u'}
    (hq : Placed (f'.comp f) q) :
    ∃ (u₁ : List ℕ) (q₁ : bottSamelson k u →ₗ[Sides k] bottSamelson k u₁)
      (q₂ : bottSamelson k u₁ →ₗ[Sides k] bottSamelson k u'),
      Placed f q₁ ∧ Placed f' q₂ ∧ q = q₂.comp q₁ := by
  induction hq with
  | here => exact ⟨_, _, _, .here, .here, rfl⟩
  | cons h _ ih =>
    obtain ⟨u₁, q₁, q₂, h₁, h₂, rfl⟩ := ih
    exact ⟨_, _, _, h₁.cons h, h₂.cons h, consMap_comp h q₁ q₂⟩

end Placed

/-- The map is realised between some frames. -/
def HasRealisation (S : ∀ v, Set (WordFrame N k v))
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') : Prop :=
  ∃ Φ ∈ S v, ∃ Φ' ∈ S v', ∃ s, Φ.rows.IsRealised Φ'.rows f s

/-- Frames of the words, connected, with a cup, a cap and the elementary maps below any letters. -/
structure HasPieces (S : ∀ v, Set (WordFrame N k v)) : Prop where
  /-- Every word has a frame. -/
  nonempty : ∀ v, (∀ x ∈ v, x + 1 < k) → (S v).Nonempty
  /-- Any two frames of a word are connected. -/
  connected : ∀ v, (∀ x ∈ v, x + 1 < k) → ∀ Φ ∈ S v, ∀ Φ' ∈ S v,
    Φ.rows.IsRealised Φ'.rows LinearMap.id 0
  /-- The row of the unit. -/
  cup : ∀ Φ ∈ S [], Φ.rows.row (unitElement k) ∈ rowsOfDegree N Φ.web (-(((N : ℤ) - 1) * k))
  /-- The column of the cap. -/
  cap : ∀ Φ ∈ S [], ∃ κ ∈ columnsOfDegree N Φ.web (-(((N : ℤ) - 1) * k)),
    ∀ m : invariants (bottSamelson k []), ∃ s, symPolyMap N s = Φ.rows.row m ⬝ᵥ κ ∧
      evalZero N ℚ s = topCoefficient N k m.1
  /-- A variable. -/
  variableMul : ∀ (v : List ℕ) (x : Fin k ⊕ Fin k) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((X x : Sides k) • (LinearMap.id : bottSamelson k v →ₗ[Sides k] bottSamelson k v)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- A thick edge appears. -/
  unit : ∀ {a : ℕ} (h : a + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv v h).symm.toLinearMap.comp (unitMap _ _ _ (letter_ne h))) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- A thick edge disappears. -/
  counit : ∀ {a : ℕ} (h : a + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((counitMap _ _ _ (letter_ne h)).comp (consEquiv v h).toLinearMap) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- A thick edge splits. -/
  split : ∀ {a : ℕ} (h : a + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv₂ v h h).symm.toLinearMap.comp
        ((splitMap _ _ _ (letter_ne h)).comp (consEquiv v h).toLinearMap)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- Two thick edges merge. -/
  merge : ∀ {a : ℕ} (h : a + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv v h).symm.toLinearMap.comp
        ((mergeMap _ _ _ (letter_ne h)).comp (consEquiv₂ v h h).toLinearMap)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- Two distant thick edges change places. -/
  exchange : ∀ {a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k) (_ : a + 1 < b ∨ b + 1 < a)
    (v : List ℕ) {w w' : List ℕ} {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv₂ v hb ha).symm.toLinearMap.comp
        ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (bottSamelson k v)).toLinearMap.comp
          (consEquiv₂ v ha hb).toLinearMap)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- The six-valent map. -/
  braid : ∀ {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
        ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g
  /-- The six-valent map back. -/
  braidBack : ∀ {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ) {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'},
    Placed ((consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
        ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap)) g →
      (∀ x ∈ w, x + 1 < k) → HasRealisation S g

namespace HasPieces

variable {S : ∀ v, Set (WordFrame N k v)} (hS : HasPieces S)

include hS

/-- Generated maps below letters are realised between some frames. -/
theorem hasRealisation {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    (hf : Generated k f) {w w' : List ℕ} {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'}
    (hg : Placed f g) (hw : ∀ x ∈ w, x + 1 < k) : HasRealisation S g := by
  induction hf generalizing w w' with
  | id v =>
    have hw' := ((hg.generated (.id v)).letters_iff).1 hw
    refine hg.of_id (P := fun g => HasRealisation S g) fun u hu => ?_
    obtain ⟨Φ, hΦ⟩ := hS.nonempty u (by rcases hu with rfl | rfl <;> assumption)
    exact ⟨Φ, hΦ, Φ, hΦ, 0, Φ.rows.isRealised_id⟩
  | comp hf hf' ih ih' =>
    obtain ⟨u, q, q', hq, hq', rfl⟩ := hg.of_comp
    have hu := ((hq.generated hf).letters_iff).1 hw
    obtain ⟨Φ, hΦ, Φ₁, hΦ₁, s, hs⟩ := ih hq hw
    obtain ⟨Φ₂, hΦ₂, Φ', hΦ', t, ht⟩ := ih' hq' hu
    have := (hs.comp (hS.connected u hu Φ₁ hΦ₁ Φ₂ hΦ₂)).comp ht
    rw [LinearMap.id_comp] at this
    exact ⟨Φ, hΦ, Φ', hΦ', _, this⟩
  | cons h _ ih => exact ih hg.of_cons hw
  | variableMul v x => exact hS.variableMul v x hg hw
  | unit h v => exact hS.unit h v hg hw
  | counit h v => exact hS.counit h v hg hw
  | split h v => exact hS.split h v hg hw
  | merge h v => exact hS.merge h v hg hw
  | exchange ha hb hab v => exact hS.exchange ha hb hab v hg hw
  | braid h v => exact hS.braid h v hg hw
  | braidBack h v => exact hS.braidBack h v hg hw

/-- **Every generated map is realised between all frames of its words.** -/
theorem exists_isRealised {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    (hf : Generated k f) (hv : ∀ x ∈ v, x + 1 < k) {Φ : WordFrame N k v} (hΦ : Φ ∈ S v)
    {Φ' : WordFrame N k v'} (hΦ' : Φ' ∈ S v') : ∃ s, Φ.rows.IsRealised Φ'.rows f s := by
  obtain ⟨Φ₁, hΦ₁, Φ₂, hΦ₂, s, hs⟩ := hS.hasRealisation hf .here hv
  have := ((hS.connected v hv Φ hΦ Φ₁ hΦ₁).comp hs).comp
    (hS.connected v' (hf.letters_iff.1 hv) Φ₂ hΦ₂ Φ' hΦ')
  rw [LinearMap.comp_id, LinearMap.id_comp] at this
  exact ⟨_, this⟩

/-- The rows of the frames are those of foams. -/
theorem isFoamRows (hv : ∀ x ∈ v, x + 1 < k) {Φ₀ : WordFrame N k []} (hΦ₀ : Φ₀ ∈ S [])
    {Φ : WordFrame N k v} (hΦ : Φ ∈ S v) : WordRows.IsFoamRows Φ₀.rows Φ.rows where
  cup := hS.cup Φ₀ hΦ₀
  cap := hS.cap Φ₀ hΦ₀
  realised_from _ hf := hS.exists_isRealised hf (fun _ h => absurd h List.not_mem_nil) hΦ₀ hΦ
  realised_to _ hg := hS.exists_isRealised hg hv hΦ hΦ₀

end HasPieces

/-- **Trace quotients are state spaces at zero.** -/
theorem HasPieces.exists_traceEquiv {S : ∀ v, Set (WordFrame N k v)} (hS : HasPieces S)
    (hN : 1 ≤ N) (hv : ∀ x ∈ v, x + 1 < k) {Φ₀ : WordFrame N k []} (hΦ₀ : Φ₀ ∈ S [])
    {Φ : WordFrame N k v} (hΦ : Φ ∈ S v) :
    ∃ T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web,
      (∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) =
        WordRows.traceClass (hS.isFoamRows hv hΦ₀ hΦ) m) ∧
      ∀ d, (tracePart N v d).map T.toLinearMap = StateSpace.partAtZero N ℚ Φ.web d := by
  have hrows := hS.isFoamRows hv hΦ₀ hΦ
  have hdetect := (isSpannedDetected_bottSamelson hN hv).detect
  have hrank : Module.finrank ℚ (traceQuotient N (bottSamelson k v)) =
      (Φ.rows.web.colourings N).card := by
    rw [(hasVinylRank_bottSamelson hN hv).2]
    exact (Φ.card_colourings hv).symm
  obtain ⟨T, hT⟩ := WordRows.exists_traceEquiv hrows (exists_generatedValue_eq hN hv) hdetect hrank
  exact ⟨T, hT, WordRows.map_tracePart hrows (exists_generatedValue_eq hN hv) hdetect hT⟩

end Vinyl

end GlFoam
