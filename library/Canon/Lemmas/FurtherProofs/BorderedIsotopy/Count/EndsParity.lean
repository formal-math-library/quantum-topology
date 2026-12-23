/-
The parity of all ends of the one-dimensional spaces of twisted curves.
-/
import Canon.Lemmas.BorderedFloer.CountModule.EndsFromModuli
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.MovingEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.ChordDomain

/-!
# The parity of the ends of all classes

The analytic theorem says that the ends of the space of twisted curves of one class of index one
are even in number.  A curve determines its class, so the same holds for the ends of all classes
together, and these are sums of products of counts.

## Main definitions

* `BorderedFloer.IsClassFamily`: sets of curves that determine their class.
* `BorderedFloer.countedCurves`: the curves of one index.
* `BorderedFloer.Isotopy.movingCount`, `BorderedFloer.Isotopy.lowerCount`: the numbers of twisted
  curves of index zero and of static ones below of index one.

## Main results

* `BorderedFloer.Isotopy.sum_ends_eq_zero`: the parity of the ends.
-/

open Set HeegaardFloer

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The sets of curves of all classes, when the class of a curve is a domain with its corners and
chords and no other class has this curve. -/
structure IsClassFamily (H : AnalyticBorderedDiagram Z) {O : Type*}
    (S : H.Generator → H.Generator → (H.Surface → ℤ) →
      List (Finset (Fin (4 * k) × Fin (4 * k))) → Set O) : Prop where
  /-- Classes are domains with corners and chords. -/
  isChordDomain : ∀ {x y n ρs o}, o ∈ S x y n ρs → IsChordDomain H x y n ρs
  /-- A curve has one class. -/
  eqOn : ∀ {x y n n' ρs o}, o ∈ S x y n ρs → o ∈ S x y n' ρs →
    EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ
  /-- Values on the curves of the diagram do not matter. -/
  congr : ∀ {x y n n' ρs o}, o ∈ S x y n ρs → EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ →
    o ∈ S x y n' ρs

/-- The curves of index `i` in the sets of curves of all classes. -/
def countedCurves (H : AnalyticBorderedDiagram Z) {O : Type*} (i : ℚ)
    (S : H.Generator → H.Generator → (H.Surface → ℤ) →
      List (Finset (Fin (4 * k) × Fin (4 * k))) → Set O)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Set O :=
  {o | ∃ n, H.embeddedIndex x y n ρs = i ∧ o ∈ S x y n ρs}

section

variable {H : AnalyticBorderedDiagram Z} {O : Type*} {i : ℚ}
  {S : H.Generator → H.Generator → (H.Surface → ℤ) →
    List (Finset (Fin (4 * k) × Fin (4 * k))) → Set O}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {o : O}

variable (i S x y ρs o) in
/-- A class of a curve of index `i`. -/
def classOf : H.Surface → ℤ :=
  Classical.epsilon fun n => H.embeddedIndex x y n ρs = i ∧ o ∈ S x y n ρs

/-- The class of a curve has this curve. -/
theorem classOf_spec (h : o ∈ countedCurves H i S x y ρs) :
    H.embeddedIndex x y (classOf i S x y ρs o) ρs = i ∧ o ∈ S x y (classOf i S x y ρs o) ρs :=
  Classical.epsilon_spec h

/-- The class of a curve of a class is this class. -/
theorem IsClassFamily.eqOn_classOf (hS : IsClassFamily H S) {n : H.Surface → ℤ}
    (hi : H.embeddedIndex x y n ρs = i) (h : o ∈ S x y n ρs) :
    EqOn (classOf i S x y ρs o) n (H.alphaSet ∪ H.betaSet)ᶜ :=
  hS.eqOn (classOf_spec ⟨n, hi, h⟩).2 h

end

/-- Four finite sets over one index have an even sum if the sums of their fibres are even. -/
theorem even_of_four_fibres {α β γ δ κ : Type*} {A : Set α} {B : Set β} {C : Set γ} {D : Set δ}
    (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) (hD : D.Finite) (f : α → κ) (g : β → κ)
    (h : γ → κ) (l : δ → κ)
    (heven : ∀ c ∈ f '' A ∪ g '' B ∪ h '' C ∪ l '' D, Even ({a ∈ A | f a = c}.ncard +
      {b ∈ B | g b = c}.ncard + {d ∈ C | h d = c}.ncard + {d ∈ D | l d = c}.ncard)) :
    Even (A.ncard + B.ncard + C.ncard + D.ncard) := by
  classical
  set K := ((((hA.image f).union (hB.image g)).union (hC.image h)).union (hD.image l)).toFinset
  have hK : ∀ c, c ∈ K ↔ c ∈ f '' A ∪ g '' B ∪ h '' C ∪ l '' D := fun c => Finite.mem_toFinset _
  rw [ncard_eq_sum_fibres hA f K fun a ha => (hK _).2 (.inl (.inl (.inl ⟨a, ha, rfl⟩))),
    ncard_eq_sum_fibres hB g K fun a ha => (hK _).2 (.inl (.inl (.inr ⟨a, ha, rfl⟩))),
    ncard_eq_sum_fibres hC h K fun a ha => (hK _).2 (.inl (.inr ⟨a, ha, rfl⟩)),
    ncard_eq_sum_fibres hD l K fun a ha => (hK _).2 (.inr ⟨a, ha, rfl⟩),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.even_sum _ fun c hc => heven c ((hK c).1 hc)

namespace Isotopy

variable {H : TwistedDiagram Z} (J : H.StructureFamily)

/-- The number mod two of the twisted curves of index zero. -/
def movingCount (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  ((countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y ρs).ncard : ZMod 2)

/-- The number mod two of the static curves below of index one, up to translation. -/
def lowerCount (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  ((countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).ncard : ZMod 2)

variable {J}

open Classical in
/-- **The ends of all classes are even in number.** -/
theorem sum_ends_eq_zero [Fintype H.Generator]
    (hl : IsClassFamily H.toAnalyticBorderedDiagram (H.lowerOrbits J))
    (hm : IsClassFamily H.toAnalyticBorderedDiagram (tautMaps H J))
    (hu : IsClassFamily H.toAnalyticBorderedDiagram (H.imageModuliSpace J))
    (hlf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite)
    (hmf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y ρs).Finite)
    (huf : ∀ x y ρs,
      (countedCurves H.toAnalyticBorderedDiagram 1 (H.imageModuliSpace J) x y ρs).Finite)
    (hJ : J ∈ H.admissibleStructures) (h : H.HasEvenEnds J) (x z : H.Generator)
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hc : IsChordChain Z (H.occupied x) ρs) :
    (∑ y, ∑ j ∈ Finset.range (ρs.length + 1),
        lowerCount J x y (ρs.take j) * movingCount J y z (ρs.drop j)) +
      (∑ y, ∑ j ∈ Finset.range (ρs.length + 1),
        movingCount J x y (ρs.take j) * H.curveCount J y z (ρs.drop j)) +
      (∑ l : Fin ρs.length, ∑ τ with IsResolution ρs[(l : ℕ)] τ ∧
          twiceIota τ = twiceIota ρs[(l : ℕ)] - 2,
        movingCount J x z (ρs.set (l : ℕ) τ)) +
      (∑ l : Fin (ρs.length - 1), ∑ τ with
          IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
          twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
            twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
            twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)),
        movingCount J x z (ρs.take (l : ℕ) ++ τ :: ρs.drop ((l : ℕ) + 2))) = 0 := by
  have hspec := fun m (hm : m < ρs.length) => levelSpec_of_hasSection (hc.hasSection m hm)
  have hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := fun ρ hρ => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hρ
    exact (hspec m hm).1
  have hinj₁ : ∀ m (hm : m < ρs.length), InjOn Prod.fst (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) :=
    fun m hm c hc d hd e => (hspec m hm).2.1 hc hd (congrArg Z.matching e)
  have hinj₂ : ∀ m (hm : m < ρs.length), InjOn Prod.snd (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) :=
    fun m hm c hc d hd e => (hspec m hm).2.2.1 hc hd (congrArg Z.matching e)
  have hmono := isStronglyBoundaryMonotone_of_isChordChain hc
  let res : (H.Surface → ℤ) → ↥((H.alphaSet ∪ H.betaSet)ᶜ) → ℤ := fun n p => n p
  have hres : ∀ {n n'}, res n = res n' ↔ EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := fun {n n'} =>
    ⟨fun e p hp => congrFun e ⟨p, hp⟩, fun e => funext fun p => e p.2⟩
  -- two stories
  let sA : Finset (H.Generator × ℕ) := Finset.univ ×ˢ Finset.range (ρs.length + 1)
  obtain ⟨hAfin, hAcard⟩ := ncard_fibred sA (fun i => countedCurves _ 1 (H.lowerOrbits J) x i.1
    (ρs.take i.2) ×ˢ countedCurves _ 0 (tautMaps H J) i.1 z (ρs.drop i.2))
    fun i _ => (hlf _ _ _).prod (hmf _ _ _)
  set A := {e : (H.Generator × ℕ) × _ | e.1 ∈ sA ∧ e.2 ∈ countedCurves _ 1 (H.lowerOrbits J) x e.1.1
    (ρs.take e.1.2) ×ˢ countedCurves _ 0 (tautMaps H J) e.1.1 z (ρs.drop e.1.2)}
  obtain ⟨hA'fin, hA'card⟩ := ncard_fibred sA (fun i => countedCurves _ 0 (tautMaps H J) x i.1
    (ρs.take i.2) ×ˢ countedCurves _ 1 (H.imageModuliSpace J) i.1 z (ρs.drop i.2))
    fun i _ => (hmf _ _ _).prod (huf _ _ _)
  set A' := {e : (H.Generator × ℕ) × _ | e.1 ∈ sA ∧ e.2 ∈ countedCurves _ 0 (tautMaps H J) x e.1.1
    (ρs.take e.1.2) ×ˢ countedCurves _ 1 (H.imageModuliSpace J) e.1.1 z (ρs.drop e.1.2)}
  -- resolved levels
  let sB : Finset ((_ : Fin ρs.length) × Finset (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.sigma fun l => Finset.univ.filter fun τ =>
      IsResolution ρs[(l : ℕ)] τ ∧ twiceIota τ = twiceIota ρs[(l : ℕ)] - 2
  obtain ⟨hBfin, hBcard⟩ := ncard_fibred sB (fun i => countedCurves _ 0 (tautMaps H J) x z
    (ρs.set i.1 i.2)) fun i _ => hmf _ _ _
  set B := {e : ((_ : Fin ρs.length) × Finset (Fin (4 * k) × Fin (4 * k))) × _ |
    e.1 ∈ sB ∧ e.2 ∈ countedCurves _ 0 (tautMaps H J) x z (ρs.set e.1.1 e.1.2)}
  -- collided levels
  let sC : Finset ((_ : Fin (ρs.length - 1)) × Finset (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.sigma fun l => Finset.univ.filter fun τ =>
      IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
        twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
          twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
          twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega))
  obtain ⟨hCfin, hCcard⟩ := ncard_fibred sC (fun i => countedCurves _ 0 (tautMaps H J) x z
    (ρs.take i.1 ++ i.2 :: ρs.drop ((i.1 : ℕ) + 2))) fun i _ => hmf _ _ _
  set C := {e : ((_ : Fin (ρs.length - 1)) × Finset (Fin (4 * k) × Fin (4 * k))) × _ |
    e.1 ∈ sC ∧ e.2 ∈ countedCurves _ 0 (tautMaps H J) x z
      (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2))}
  suffices key : Even (A.ncard + A'.ncard + B.ncard + C.ncard) by
    have h2 := (ZMod.natCast_eq_zero_iff_even).2 key
    simp only [Nat.cast_add, hAcard, hA'card, hBcard, hCcard, Nat.cast_sum, sA, sB, sC,
      Finset.sum_product, Finset.sum_sigma, ncard_prod, Nat.cast_mul] at h2
    simp only [AnalyticBorderedDiagram.curveCount_eq_imageCount hJ]
    exact h2
  -- facts on the levels
  have hres' : ∀ (l : Fin ρs.length) τ, IsResolution ρs[(l : ℕ)] τ →
      ChordIota.mult τ = ChordIota.mult ρs[(l : ℕ)] ∧ ∀ c ∈ τ, c.1 < c.2 := fun l τ hr =>
    mult_of_isWeak (hup _ (List.getElem_mem _))
      ((isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ l l.2) (hinj₂ l l.2)).1 hr)
  have hcol' : ∀ (l : ℕ) (hl : l + 1 < ρs.length),
      ((joinChordSets (ρs[l]'(by omega)) ρs[l + 1]).card +
          (composablePairs (ρs[l]'(by omega)) ρs[l + 1]).card =
        (ρs[l]'(by omega)).card + (ρs[l + 1]).card ↔
        IsCollision (ρs[l]'(by omega)) ρs[l + 1]
          (joinChordSets (ρs[l]'(by omega)) ρs[l + 1])) ∧
      ∀ τ, IsCollision (ρs[l]'(by omega)) ρs[l + 1] τ →
        τ = joinChordSets (ρs[l]'(by omega)) ρs[l + 1] ∧
        ChordIota.mult τ =
          ChordIota.mult (ρs[l]'(by omega)) + ChordIota.mult ρs[l + 1] ∧
        ∀ c ∈ τ, c.1 < c.2 := fun l hl => by
    refine ⟨(card_joinChordSets_eq_iff (hinj₁ l _) (hinj₂ l _) (hinj₁ _ hl)
      (hinj₂ _ hl)).trans ⟨fun hd => ⟨hd, joinChordSets_eq _ _⟩, And.left⟩, fun τ hτ => ?_⟩
    obtain ⟨hd, rfl⟩ := hτ
    rw [← joinChordSets_eq]
    exact ⟨rfl, mult_joinChordSets (hinj₁ l _) (hinj₂ l _) (hinj₁ _ hl) (hinj₂ _ hl)
      (hup _ (List.getElem_mem _)) (hup _ (List.getElem_mem _)) hd⟩
  refine even_of_four_fibres hAfin hA'fin hBfin hCfin
    (fun e => res (classOf 1 (H.lowerOrbits J) x e.1.1 (ρs.take e.1.2) e.2.1 +
      classOf 0 (tautMaps H J) e.1.1 z (ρs.drop e.1.2) e.2.2))
    (fun e => res (classOf 0 (tautMaps H J) x e.1.1 (ρs.take e.1.2) e.2.1 +
      classOf 1 (H.imageModuliSpace J) e.1.1 z (ρs.drop e.1.2) e.2.2))
    (fun e => res (classOf 0 (tautMaps H J) x z (ρs.set e.1.1 e.1.2) e.2))
    (fun e => res (classOf 0 (tautMaps H J) x z
      (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2)) e.2))
    fun κ hκ => ?_
  obtain ⟨n, rfl, hindex⟩ : ∃ n : H.Surface → ℤ, res n = κ ∧ H.embeddedIndex x z n ρs = 1 := by
    rcases hκ with ((⟨e, ⟨hi, hO⟩, rfl⟩ | ⟨e, ⟨hi, hO⟩, rfl⟩) | ⟨e, ⟨hi, hO⟩, rfl⟩) |
      ⟨e, ⟨hi, hO⟩, rfl⟩
    · obtain ⟨i₁, m₁⟩ := classOf_spec hO.1
      obtain ⟨i₂, m₂⟩ := classOf_spec hO.2
      have he := (hl.isChordDomain m₁).embeddedIndex_add (hm.isChordDomain m₂)
      rw [List.take_append_drop, i₁, i₂, add_zero] at he
      exact ⟨_, rfl, he⟩
    · obtain ⟨i₁, m₁⟩ := classOf_spec hO.1
      obtain ⟨i₂, m₂⟩ := classOf_spec hO.2
      have he := (hm.isChordDomain m₁).embeddedIndex_add (hu.isChordDomain m₂)
      rw [List.take_append_drop, i₁, i₂, zero_add] at he
      exact ⟨_, rfl, he⟩
    · obtain ⟨i, -⟩ := classOf_spec hO
      refine ⟨_, rfl, ?_⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [embeddedIndex_set hup e.1.1.2 (hres' _ _ hi.1).2 (hres' _ _ hi.1).1, hi.2] at i
      push_cast at i
      linarith
    · obtain ⟨i, -⟩ := classOf_spec hO
      refine ⟨_, rfl, ?_⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨-, hm, hu⟩ := (hcol' e.1.1 (by omega)).2 _ hi.1
      rw [embeddedIndex_collide hup (by omega) hu hm, hi.2] at i
      push_cast at i
      linarith
  obtain ⟨⟨f₁, f₂, f₃, f₄, f₅⟩, heven⟩ := (h x z n ρs hne hmono).2 hindex
  have eA : {e ∈ A | res (classOf 1 (H.lowerOrbits J) x e.1.1 (ρs.take e.1.2) e.2.1 +
      classOf 0 (tautMaps H J) e.1.1 z (ρs.drop e.1.2) e.2.2) = res n}.ncard =
      (H.lowerEnds J x z n ρs).ncard := by
    refine ncard_congr (fun e _ => (e.1.1, e.1.2, e.2.1, e.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨hi, hO₁, hO₂⟩, he⟩
      simp only [sA, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hi
      exact ⟨by simpa using (by omega : j ≤ ρs.length), _, _, fun p hp => hres.1 he hp,
        (classOf_spec hO₁).1, (classOf_spec hO₂).1, (classOf_spec hO₁).2, (classOf_spec hO₂).2⟩
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨y', j'⟩, O₁', O₂'⟩ - - he
      simp only [Prod.ext_iff] at he ⊢
      tauto
    · rintro ⟨y, j, O₁, O₂⟩ ⟨hj, n₁, n₂, hsum, i₁, i₂, m₁, m₂⟩
      refine ⟨((y, j), O₁, O₂), ⟨⟨?_, ⟨n₁, i₁, m₁⟩, n₂, i₂, m₂⟩, hres.2 fun p hp => ?_⟩, rfl⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩
      · exact (congrArg₂ (· + ·) (hl.eqOn_classOf i₁ m₁ hp) (hm.eqOn_classOf i₂ m₂ hp)).trans
          (hsum p hp)
  have eA' : {e ∈ A' | res (classOf 0 (tautMaps H J) x e.1.1 (ρs.take e.1.2) e.2.1 +
      classOf 1 (H.imageModuliSpace J) e.1.1 z (ρs.drop e.1.2) e.2.2) = res n}.ncard =
      (H.upperEnds J x z n ρs).ncard := by
    refine ncard_congr (fun e _ => (e.1.1, e.1.2, e.2.1, e.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨hi, hO₁, hO₂⟩, he⟩
      simp only [sA, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hi
      exact ⟨by simpa using (by omega : j ≤ ρs.length), _, _, fun p hp => hres.1 he hp,
        (classOf_spec hO₁).1, (classOf_spec hO₂).1, (classOf_spec hO₁).2, (classOf_spec hO₂).2⟩
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨y', j'⟩, O₁', O₂'⟩ - - he
      simp only [Prod.ext_iff] at he ⊢
      tauto
    · rintro ⟨y, j, O₁, O₂⟩ ⟨hj, n₁, n₂, hsum, i₁, i₂, m₁, m₂⟩
      refine ⟨((y, j), O₁, O₂), ⟨⟨?_, ⟨n₁, i₁, m₁⟩, n₂, i₂, m₂⟩, hres.2 fun p hp => ?_⟩, rfl⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩
      · exact (congrArg₂ (· + ·) (hm.eqOn_classOf i₁ m₁ hp) (hu.eqOn_classOf i₂ m₂ hp)).trans
          (hsum p hp)
  have eB : {e ∈ B | res (classOf 0 (tautMaps H J) x z (ρs.set e.1.1 e.1.2) e.2) = res n}.ncard =
      (H.joinEnds J x z n ρs).ncard + (H.oddShuffleEnds J x z n ρs).ncard := by
    rw [← ncard_union_eq ?_ f₃ f₄]
    swap
    · rw [disjoint_left]
      rintro e ⟨hl, hs, -⟩ ⟨_, hs', -⟩
      exact not_isWeakShuffle_of_isWeakSplitting hs hs'
    refine ncard_congr (fun e _ => ((e.1.1 : ℕ), e.1.2, e.2)) ?_ ?_ ?_
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨hi, hO⟩, he⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hm' := hm.congr (classOf_spec hO).2 (hres.1 he)
      have hi' : H.embeddedIndex x z n (ρs.set l τ) = 0 :=
        (embeddedIndex_congr (hres.1 he)).symm.trans (classOf_spec hO).1
      exact ((isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ l l.2)
        (hinj₂ l l.2)).1 hi.1).imp (fun hw => ⟨l.2, hw, hi', hm'⟩) fun hw => ⟨l.2, hw, hi', hm'⟩
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨l', τ'⟩, O'⟩ - - he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hl, rfl, rfl⟩ := he
      obtain rfl : l = l' := Fin.ext hl
      rfl
    · intro e he
      obtain ⟨hl, hr, hi', hm'⟩ : ∃ hl : e.1 < ρs.length, IsResolution ρs[e.1] e.2.1 ∧
          H.embeddedIndex x z n (ρs.set e.1 e.2.1) = 0 ∧
            e.2.2 ∈ tautMaps H J x z n (ρs.set e.1 e.2.1) := by
        rcases he with ⟨hl, hw, hi', hm'⟩ | ⟨hl, hw, hi', hm'⟩
        exacts [⟨hl, (isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ _ hl)
          (hinj₂ _ hl)).2 (.inl hw), hi', hm'⟩, ⟨hl, (isResolution_iff_isWeak
            (hup _ (List.getElem_mem _)) (hinj₁ _ hl) (hinj₂ _ hl)).2 (.inr hw), hi', hm'⟩]
      refine ⟨(⟨⟨e.1, hl⟩, e.2.1⟩, e.2.2), ⟨⟨?_, n, hi', hm'⟩,
        hres.2 (hm.eqOn_classOf hi' hm')⟩, rfl⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hr, ?_⟩
      obtain ⟨hmu, hu⟩ := hres' ⟨e.1, hl⟩ _ hr
      rw [embeddedIndex_set hup hl hu hmu, hindex] at hi'
      exact_mod_cast (by linarith : (twiceIota e.2.1 : ℚ) = twiceIota ρs[e.1] - 2)
  have eC : {e ∈ C | res (classOf 0 (tautMaps H J) x z
      (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2)) e.2) = res n}.ncard =
      (H.collisionEnds J x z n ρs).ncard := by
    refine ncard_congr (fun e _ => ((e.1.1 : ℕ), e.2)) ?_ ?_ ?_
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨hi, hO⟩, he⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hl : (l : ℕ) + 1 < ρs.length := by omega
      obtain ⟨rfl, -, -⟩ := (hcol' l hl).2 τ hi.1
      exact ⟨hl, (hcol' l hl).1.2 hi.1,
        (embeddedIndex_congr (hres.1 he)).symm.trans (classOf_spec hO).1,
        hm.congr (classOf_spec hO).2 (hres.1 he)⟩
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨l', τ'⟩, O'⟩ ⟨⟨hi, -⟩, -⟩ ⟨⟨hi', -⟩, -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hl, rfl⟩ := he
      obtain rfl : l = l' := Fin.ext hl
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have hl' : (l : ℕ) + 1 < ρs.length := by omega
      rw [((hcol' l hl').2 τ hi.1).1, ((hcol' l hl').2 τ' hi'.1).1]
    · rintro ⟨l, O⟩ ⟨hl, hcard, hi', hm'⟩
      have hcl' := (hcol' l hl).1.1 hcard
      obtain ⟨-, hmu, hu⟩ := (hcol' l hl).2 _ hcl'
      refine ⟨(⟨⟨l, by omega⟩, joinChordSets (ρs[l]'(by omega)) ρs[l + 1]⟩, O),
        ⟨⟨?_, n, hi', hm'⟩, hres.2 (hm.eqOn_classOf hi' hm')⟩, rfl⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcl', ?_⟩
      replace hi' : H.embeddedIndex x z n _ = 0 := hi'
      rw [embeddedIndex_collide hup hl hu hmu, hindex] at hi'
      exact_mod_cast (by linarith : (twiceIota (joinChordSets ρs[l] ρs[l + 1]) : ℚ) =
        twiceIota ρs[l] + twiceIota ρs[l + 1] +
          twiceLink ρs[l] ρs[l + 1])
  rw [eA, eA', eB, eC, ← add_assoc]
  exact heven

end Isotopy

end BorderedFloer
