import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantChains

/-!
# Chains of triples of levels ordered by their middle levels

The triples `first ≤ level ≤ last` of levels of a simplex, ordered by the middle level alone, form
an indiscrete thickening of the simplex.  It contains the chains that are increasing for the order
of parts and the simplex itself, by the triples with all three levels equal; both inclusions are
natural in the simplex, so the thickening compares functions on the parts of constant chains with
functions on simplices.

## Main definitions

* `LanglandsTheory.LevelFibre.levelChains n`: the chains.
* `LanglandsTheory.LevelFibre.ascending n`, `chainsWithin n A`: the increasing chains and those
  with levels in a set.
* `LanglandsTheory.LevelFibre.switchChains`: the homotopies between changes of triples that keep
  the middle level.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open LanglandsSpectral (LevelTriple tripleMap atTime)

noncomputable section

namespace LanglandsTheory.LevelFibre

variable {n m j : ℕ}

/-- The middle level of a triple. -/
abbrev middle (t : LevelTriple n) : Fin (n + 1) := t.1.2.1

/-- The chains of triples whose middle levels increase. -/
def levelChains (n : ℕ) : SSet.{w} where
  obj d := ULift.{w} {c : Fin (d.unop.len + 1) → LevelTriple n // Monotone fun i => middle (c i)}
  map θ := ↾fun c =>
    ⟨⟨c.down.1 ∘ θ.unop.toOrderHom, c.down.2.comp θ.unop.toOrderHom.monotone⟩⟩

/-- The triples of a chain. -/
abbrev tripleAt {d : SimplexCategoryᵒᵖ} (c : (levelChains.{w} n).obj d)
    (i : Fin (d.unop.len + 1)) : LevelTriple n :=
  c.down.1 i

/-- Chains with the same triples are equal. -/
theorem levelChains_ext {d : SimplexCategoryᵒᵖ} {c c' : (levelChains.{w} n).obj d}
    (h : ∀ i, tripleAt c i = tripleAt c' i) : c = c' :=
  ULift.ext _ _ (Subtype.ext (funext h))

/-- The chains that increase in the order of parts. -/
def ascending (n : ℕ) : (levelChains.{w} n).Subcomplex where
  obj _ := {c | Monotone c.down.1}
  map θ _ hc := fun _ _ h => hc (θ.unop.toOrderHom.monotone h)

/-- The chains all of whose levels lie in a set. -/
def chainsWithin (n : ℕ) (A : Finset (Fin (n + 1))) : (levelChains.{w} n).Subcomplex where
  obj _ := {c | ∀ i, (tripleAt c i).1.1 ∈ A ∧ middle (tripleAt c i) ∈ A ∧
    OrderDual.ofDual (tripleAt c i).1.2.2 ∈ A}
  map θ _ hc i := hc (θ.unop.toOrderHom i)

/-- The image of chains under a map of levels. -/
def mapChains (θ : Fin (m + 1) →o Fin (n + 1)) : levelChains.{w} m ⟶ levelChains.{w} n where
  app _ := ↾fun c => ⟨⟨fun i => tripleMap θ (tripleAt c i), θ.monotone.comp c.down.2⟩⟩

/-- Images of chains compose. -/
theorem mapChains_comp (θ : Fin (m + 1) →o Fin (n + 1)) (μ : Fin (j + 1) →o Fin (m + 1)) :
    mapChains.{w} μ ≫ mapChains θ = mapChains (θ.comp μ) :=
  rfl

/-- The identity of levels keeps chains. -/
theorem mapChains_id : mapChains.{w} (OrderHom.id (α := Fin (n + 1))) = 𝟙 _ :=
  rfl

/-- An injective map of levels is injective on triples. -/
theorem tripleMap_injective {θ : Fin (m + 1) →o Fin (n + 1)} (hθ : Function.Injective θ) :
    Function.Injective (tripleMap θ) := fun t t' h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (hθ (congrArg Prod.fst h' :))
    (Prod.ext (hθ (congrArg (fun x => x.2.1) h' :)) (hθ (congrArg (fun x => x.2.2) h' :))))

/-- An injective map of levels reflects the order of triples. -/
theorem le_of_tripleMap_le {θ : Fin (m + 1) →o Fin (n + 1)} (hθ : Function.Injective θ)
    {t t' : LevelTriple m} (h : tripleMap θ t ≤ tripleMap θ t') : t ≤ t' :=
  have hle : ∀ {a b : Fin (m + 1)}, θ a ≤ θ b → a ≤ b := fun {_ _} =>
    (θ.monotone.strictMono_of_injective hθ).le_iff_le.1
  ⟨hle h.1, hle h.2.1, hle h.2.2⟩

/-- An injective map of levels is injective on chains. -/
theorem mapChains_app_injective {θ : Fin (m + 1) →o Fin (n + 1)} (hθ : Function.Injective θ)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((mapChains.{w} θ).app d) := fun _ _ h =>
  levelChains_ext fun i => tripleMap_injective hθ (congrArg (fun e => tripleAt e i) h)

/-- A chain with levels in the image of an injective map comes from a chain. -/
theorem exists_mapChains_eq {θ : Fin (m + 1) →o Fin (n + 1)} (hθ : Function.Injective θ)
    {A : Finset (Fin (n + 1))} (hA : ↑A ⊆ Set.range θ) {d : SimplexCategoryᵒᵖ}
    {c : (levelChains.{w} n).obj d} (hc : c ∈ (chainsWithin n A).obj d) :
    ∃ e, (mapChains θ).app d e = c := by
  have hle : ∀ {a b : Fin (m + 1)}, θ a ≤ θ b → a ≤ b := fun {_ _} =>
    (θ.monotone.strictMono_of_injective hθ).le_iff_le.1
  choose f hf using fun i => hA (hc i).1
  choose l hl using fun i => hA (hc i).2.1
  choose la hla using fun i => hA (hc i).2.2
  refine ⟨⟨⟨fun i => ⟨(f i, l i, OrderDual.toDual (la i)), ?_, ?_⟩, fun i i' h => ?_⟩⟩,
    levelChains_ext fun i => Subtype.ext (Prod.ext (hf i) (Prod.ext (hl i) ?_))⟩
  · exact hle ((hf i).le.trans ((tripleAt c i).2.1.trans (hl i).ge))
  · exact hle ((hl i).le.trans ((tripleAt c i).2.2.trans (hla i).ge))
  · exact hle ((hl i).le.trans ((c.down.2 h).trans (hl i').ge))
  · exact congrArg OrderDual.toDual (hla i)

/-- The middle levels of a chain, as a simplex. -/
def levelOf (n : ℕ) : levelChains.{w} n ⟶ (Δ[n] : SSet.{w}) where
  app _ := ↾fun c => SSet.stdSimplex.objMk ⟨fun i => middle (tripleAt c i), c.down.2⟩
  naturality _ _ _ := rfl

/-- The triple with all levels equal. -/
abbrev constTriple (i : Fin (n + 1)) : LevelTriple n :=
  ⟨(i, i, OrderDual.toDual i), le_rfl, le_rfl⟩

/-- The simplex among the chains, by the triples with all levels equal. -/
def diagonal (n : ℕ) : (Δ[n] : SSet.{w}) ⟶ levelChains.{w} n where
  app _ := ↾fun x =>
    ⟨⟨fun i => constTriple (stdSimplex.asOrderHom x i), (stdSimplex.asOrderHom x).monotone⟩⟩
  naturality _ _ _ := rfl

/-- The levels of the simplex are its vertices. -/
theorem diagonal_levelOf (n : ℕ) : diagonal.{w} n ≫ levelOf n = 𝟙 _ := by
  ext d x
  exact stdSimplex.ext _ _ fun _ => rfl

/-- Middle levels are natural in the simplex. -/
theorem mapChains_levelOf (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    mapChains.{w} θ.toOrderHom ≫ levelOf n = levelOf m ≫ stdSimplex.map θ := by
  ext d c
  exact stdSimplex.ext _ _ fun _ => rfl

/-- The diagonal is natural in the simplex. -/
theorem diagonal_mapChains (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    diagonal.{w} m ≫ mapChains θ.toOrderHom = stdSimplex.map θ ≫ diagonal n := by
  ext d x
  exact levelChains_ext fun _ => rfl

section Moves

/-- The homotopy from one change of triples to another, both keeping the middle level. -/
def switchChains (f g : LevelTriple n → LevelTriple n) (hf : ∀ t, middle (f t) = middle t)
    (hg : ∀ t, middle (g t) = middle t) :
    (Δ[1] : SSet.{w}) ⊗ levelChains.{w} n ⟶ levelChains.{w} n where
  app _ := ↾fun x =>
    ⟨⟨fun i => if stdSimplex.asOrderHom x.1 i = 0 then f (tripleAt x.2 i) else g (tripleAt x.2 i),
      fun i i' h => by
        dsimp only
        split_ifs <;> simp only [hf, hg] <;> exact x.2.down.2 h⟩⟩
  naturality _ _ _ := rfl

variable {f g : LevelTriple n → LevelTriple n} {hf : ∀ t, middle (f t) = middle t}
  {hg : ∀ t, middle (g t) = middle t}

/-- The triples of a switched chain. -/
theorem tripleAt_switchChains {d : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{w}) ⊗ levelChains.{w} n).obj d) (i : Fin (d.unop.len + 1)) :
    tripleAt ((switchChains f g hf hg).app d x) i =
      if stdSimplex.asOrderHom x.1 i = 0 then f (tripleAt x.2 i) else g (tripleAt x.2 i) :=
  rfl

/-- At the start the first change is made. -/
theorem tripleAt_switchChains_zero {d : SimplexCategoryᵒᵖ} (c : (levelChains.{w} n).obj d)
    (i : Fin (d.unop.len + 1)) :
    tripleAt ((atTime 0 _ ≫ switchChains f g hf hg).app d c) i = f (tripleAt c i) := by
  change (if (0 : Fin 2) = 0 then f (tripleAt c i) else g (tripleAt c i)) = _
  exact if_pos rfl

/-- At the end the second change is made. -/
theorem tripleAt_switchChains_one {d : SimplexCategoryᵒᵖ} (c : (levelChains.{w} n).obj d)
    (i : Fin (d.unop.len + 1)) :
    tripleAt ((atTime 1 _ ≫ switchChains f g hf hg).app d c) i = g (tripleAt c i) := by
  change (if (1 : Fin 2) = 0 then f (tripleAt c i) else g (tripleAt c i)) = _
  exact if_neg (by decide)

/-- Switching commutes with maps of levels when both changes do. -/
theorem whiskerLeft_mapChains_switchChains {f' g' : LevelTriple m → LevelTriple m}
    {hf' : ∀ t, middle (f' t) = middle t} {hg' : ∀ t, middle (g' t) = middle t}
    (θ : Fin (m + 1) →o Fin (n + 1)) (h₁ : ∀ t, tripleMap θ (f' t) = f (tripleMap θ t))
    (h₂ : ∀ t, tripleMap θ (g' t) = g (tripleMap θ t)) :
    switchChains f' g' hf' hg' ≫ mapChains θ =
      (Δ[1] : SSet.{w}) ◁ mapChains θ ≫ switchChains f g hf hg := by
  ext d x
  refine levelChains_ext fun i => (apply_ite (tripleMap θ) _ _ _).trans ?_
  rw [h₁, h₂]
  rfl

end Moves

/-- The triple of a middle level that is smallest in the order of parts. -/
def lowest (t : LevelTriple n) : LevelTriple n :=
  ⟨(0, middle t, OrderDual.toDual (Fin.last n)), Fin.zero_le _, Fin.le_last _⟩

/-- It keeps the middle level. -/
theorem middle_lowest (t : LevelTriple n) : middle (lowest t) = middle t :=
  rfl

/-- It is below. -/
theorem lowest_le (t : LevelTriple n) : lowest t ≤ t :=
  ⟨Fin.zero_le _, le_rfl, Fin.le_last _⟩

/-- It increases with the middle level. -/
theorem lowest_le_lowest {t t' : LevelTriple n} (h : middle t ≤ middle t') :
    lowest t ≤ lowest t' :=
  ⟨le_rfl, h, le_rfl⟩

/-- **The move onto the increasing chains** keeps them. -/
theorem switchChains_lowest_mem {d : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{w}) ⊗ levelChains.{w} n).obj d) (hx : x.2 ∈ (ascending n).obj d) :
    (switchChains lowest id middle_lowest fun _ => rfl).app d x ∈ (ascending n).obj d := by
  intro i i' h
  change (if _ then _ else _) ≤ if _ then _ else _
  have ht := (stdSimplex.asOrderHom x.1).monotone h
  split_ifs with h₁ h₂ h₂
  · exact lowest_le_lowest (x.2.down.2 h)
  · exact (lowest_le _).trans (hx h)
  · exact absurd (le_antisymm (ht.trans h₂.le) (Fin.zero_le _)) h₁
  · exact hx h

end LanglandsTheory.LevelFibre

end
