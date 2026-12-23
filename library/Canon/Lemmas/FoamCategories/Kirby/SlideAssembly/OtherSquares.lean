/-
The generators at the components off a band through squares of the two cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideExistence

/-!
# The squares of the other components

A generator at a component off the bundles has maps on both cables.  If these commute with the map
from the cable of one diagram to that of the other through the saddle, then they become maps of
the levels that pass the saddle, as band slides need: conjugate one map of each cable, any other
being a unit times it.

## Main results

* `FoamCat.TangleMarking.exists_otherSquares`: the maps of the levels from one square of cables.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

section Conjugation

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {A A' B B' X X' Y Y' : C} (θ : A ≅ X) (θ' : A' ≅ X') (η : B ≅ Y) (η' : B' ≅ Y')

/-- A multiple of a map through identifications is the multiple of its conjugate. -/
theorem smul_comp_conj (f : A ⟶ A') (c : k) :
    (c • f) ≫ θ'.hom = c • (θ.hom ≫ θ.inv ≫ f ≫ θ'.hom) := by
  simp

/-- The conjugates of the maps of a square commute with its middle map. -/
theorem conj_comp_of_square (S : X ⟶ Y) (S' : X' ⟶ Y') (f' : A ⟶ A') (f : B ⟶ B') (c : k)
    (h : f' ≫ θ'.hom ≫ S' ≫ η'.inv = c • (θ.hom ≫ S ≫ η.inv ≫ f)) :
    (θ.inv ≫ f' ≫ θ'.hom) ≫ S' = c • (S ≫ η.inv ≫ f ≫ η'.hom) := by
  have h' := congrArg (θ.inv ≫ · ≫ η'.hom) h
  simpa using h'

end Conjugation

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))

/-- The colour beside the mark does not change with a component off the bundles. -/
theorem cableBase_insertNth_update {μ : Fin n → ℕ} {j : Fin n}
    (hJ : some (i.succAbove j) ≠ J) (x : ℕ) :
    cableBase (i.insertNth 0 (Function.update μ j x)) J = cableBase (i.insertNth 0 μ) J := by
  rcases J with _ | c
  · rfl
  rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨l, rfl⟩
  · simp [cableBase]
  · have : l ≠ j := fun e => hJ (e ▸ rfl)
    simp [cableBase, this]

omit [Field k] in
/-- The shifts of the ladder do not see the shift inserted. -/
theorem ladderShift_insertNth (t : Fin n → ℤ) (x : ℤ) :
    M.ladderShift i (i.insertNth x t) = M.ladderShift i (i.insertNth 0 t) ∧
      M.ladderShift' i (i.insertNth x t) = M.ladderShift' i (i.insertNth 0 t) := by
  rw [← Fin.update_insertNth (α := fun _ => ℤ) i 0 x t]
  exact M.ladderShift_update i _ x

/-- **The maps of the levels of a generator at another component**, from its square through the
saddle between the two cables; the scalar of a dot is one. -/
theorem exists_otherSquares
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (j : Fin n) (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + g.dom + b = μ j) :
    let t₁ := Function.update t j (t j - g.degree)
    let μ₁ := Function.update μ j (a + g.cod + b)
    ∀ (m N : ℕ) (hN : m + cableBase (i.insertNth 0 μ) J = N)
      (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N),
    (∀ f' f, M'.IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
        (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f' →
      M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
        (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, (g = .dot → c = 1) ∧
        f' ≫ (θ₁ t₁ μ₁ _ m).hom ≫ ladderSaddle hsite hwidth t₁ μ₁ m N hN₁ ≫
            (θ₀ t₁ μ₁ _ N).inv =
          (c : k) • ((θ₁ t μ _ m).hom ≫ ladderSaddle hsite hwidth t μ m N hN ≫
            (θ₀ t μ _ N).inv ≫ f)) →
    ∃ (Γ : ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m ⟶
        ladderLevel (k := k) hsite hwidth t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m)
      (Γ' : ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N ⟶
        ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 (-(N : ℤ)) N),
      (∀ f, M'.IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
        ∃ c : kˣ, (g = .dot → c = 1) ∧
          f ≫ (θ₁ t₁ μ₁ _ m).hom = (c : k) • ((θ₁ t μ _ m).hom ≫ Γ)) ∧
      (∃ c : kˣ, (g = .dot → c = 1) ∧ Γ ≫ ladderSaddle hsite hwidth t₁ μ₁ m N hN₁ =
        (c : k) • (ladderSaddle hsite hwidth t μ m N hN ≫ Γ')) ∧
      ∀ f, M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
          (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
        ∃ c : kˣ, (g = .dot → c = 1) ∧
          f ≫ (θ₀ t₁ μ₁ _ N).hom = (c : k) • ((θ₀ t μ _ N).hom ≫ Γ') := by
  intro t₁ μ₁ m N hN hN₁ hsq
  have hy : ∀ (x : ℤ) (K : ℕ),
      a + g.dom + b = i.insertNth (α := fun _ => ℕ) K μ (i.succAbove j) ∧
      a + g.cod + b = i.insertNth (α := fun _ => ℕ) K μ₁ (i.succAbove j) ∧
      g.degree = i.insertNth (α := fun _ => ℤ) x t (i.succAbove j) -
        i.insertNth (α := fun _ => ℤ) x t₁ (i.succAbove j) ∧
      ∀ l, l ≠ i.succAbove j →
        i.insertNth (α := fun _ => ℤ) x t l = i.insertNth (α := fun _ => ℤ) x t₁ l ∧
        i.insertNth (α := fun _ => ℕ) K μ l = i.insertNth (α := fun _ => ℕ) K μ₁ l := by
    refine fun x K => ⟨by simpa using hn, by simp [μ₁], by simp [t₁], fun l hl => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨p, rfl⟩
    · simp
    · have hp : p ≠ j := fun e => hl (e ▸ rfl)
      simp [t₁, μ₁, hp]
  obtain ⟨hn', hm', hd', ho'⟩ := hy (-(m : ℤ)) m
  obtain ⟨hn'', hm'', hd'', ho''⟩ := hy (-(N : ℤ)) N
  obtain ⟨f', hf'⟩ := M'.exists_isGenMap (k := k) g hn' hm' hd' ho'
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) g hn'' hm'' hd'' ho''
  refine ⟨(θ₁ t μ _ m).inv ≫ f' ≫ (θ₁ t₁ μ₁ _ m).hom,
    (θ₀ t μ _ N).inv ≫ f ≫ (θ₀ t₁ μ₁ _ N).hom, fun φ hφ => ?_, ?_, fun φ hφ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := M'.exists_unit_of_isGenMap g hn' hm' hd' ho' hφ hf'
    exact ⟨c, hc, smul_comp_conj (θ₁ t μ _ m) (θ₁ t₁ μ₁ _ m) f' (c : k)⟩
  · obtain ⟨c, hc, e⟩ := hsq f' f hf' hf
    exact ⟨c, hc, conj_comp_of_square (θ₁ t μ _ m) (θ₁ t₁ μ₁ _ m) (θ₀ t μ _ N) (θ₀ t₁ μ₁ _ N)
      _ _ f' f (c : k) e⟩
  · obtain ⟨c, hc, rfl⟩ := M.exists_unit_of_isGenMap g hn'' hm'' hd'' ho'' hφ hf
    exact ⟨c, hc, smul_comp_conj (θ₀ t μ _ N) (θ₀ t₁ μ₁ _ N) f (c : k)⟩

end FoamCat.TangleMarking

end
