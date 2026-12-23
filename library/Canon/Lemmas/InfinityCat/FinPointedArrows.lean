import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.CategoryTheory.Monoidal.Symmetric.Lax

/-!
# Simplicial subsets of `N(Fin∗)` cut out by a class of maps

For a class `W` of maps of finite pointed sets, `SSet.arrowsSubcomplex W` is the simplicial
subset of the nerve `N(Fin∗)` made of the simplices all of whose arrows lie in `W`. When `W`
contains the identities and is closed under composition this is the nerve of the wide
subcategory of `Fin∗` with the maps of `W`.

Since the inclusion into `N(Fin∗)` is a monomorphism, a lifting problem against it has a solution
exactly when the simplex downstairs lies in the subset. This file reads the three kinds of lifting
problems that occur in the definition of an ∞-operad in terms of `W`:

* `arrowsSubcomplex.innerFibrations_ι`: the inclusion is an inner fibration as soon as `W`
  contains the identities and is closed under composition;
* `arrowsSubcomplex.isCocartesianEdge_ι`: an edge `e` is coCartesian as soon as `W` can be
  cancelled along it (`e ≫ h ∈ W` implies `h ∈ W`);
* `arrowsSubcomplex.exists_fill`: the Segal lifting problems at `⟨n⟩` can be solved as soon as a map
  into `⟨n⟩` lies in `W` whenever its composites with the maps `ρⁱ : ⟨n⟩ → ⟨1⟩` do.

Conversely (`arrowsSubcomplex.of_fill_zero`), solving the Segal lifting problems of the lowest
dimension forces that last closure property.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SSet

/-- The simplicial subset of `N(Fin∗)` made of the simplices all of whose arrows lie in `W`. -/
def arrowsSubcomplex (W : MorphismProperty FinPointed) : (finPointedNerve.{u}).Subcomplex where
  obj n := {s | ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j), W (s.down.map (homOfLE h))}
  map g _ hs _ _ h := hs _ _ (g.unop.toOrderHom.monotone h)

namespace arrowsSubcomplex

variable {W : MorphismProperty FinPointed}

/-- A simplex all of whose arrows `a → b`, `a < b`, lie in `W` lies in the subset, if `W`
contains the identities. -/
theorem mem_of_arrows (hid : ∀ a : FinPointed, W (𝟙 a)) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : ∀ a b (hab : a < b), W (s.down.map (homOfLE hab.le))) :
    s ∈ (arrowsSubcomplex W).obj (op ⦋m⦌) := by
  intro a b hab
  rcases hab.lt_or_eq with hab | rfl
  · exact h a b hab
  · rw [show s.down.map (homOfLE hab) = 𝟙 _ from s.down.map_id a]
    exact hid _

/-- Every vertex of `N(Fin∗)` lies in the subset, if `W` contains the identities. -/
theorem vertex_mem (hid : ∀ a : FinPointed, W (𝟙 a)) (x : finPointedNerve.{u} _⦋0⦌) :
    x ∈ (arrowsSubcomplex W).obj (op ⦋0⦌) :=
  mem_of_arrows hid x fun a b hab => absurd hab (by fin_cases a; fin_cases b; decide)

/-- An edge of `N(Fin∗)` in the subset is a map of `W`. -/
theorem hom_of_mem_one {x : finPointedNerve.{u} _⦋1⦌}
    (h : x ∈ (arrowsSubcomplex W).obj (op ⦋1⦌)) : W x.down.hom :=
  h 0 1 (by decide)

/-- An edge of `N(Fin∗)` lies in the subset iff it is a map of `W`, if `W` contains the
identities. -/
theorem mem_one_iff (hid : ∀ a : FinPointed, W (𝟙 a)) (x : finPointedNerve.{u} _⦋1⦌) :
    x ∈ (arrowsSubcomplex W).obj (op ⦋1⦌) ↔ W x.down.hom := by
  refine ⟨hom_of_mem_one, fun h => mem_of_arrows hid x fun i j hij => ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  have hl := Fin.lt_def.1 hij
  simp only [SimplexCategory.len_mk] at hi hj
  obtain rfl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  obtain rfl : j = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
  exact h

/-- A simplex of `N(Fin∗)` lying in a simplicial subset, as a map into it. -/
def liftOfMem (S : (finPointedNerve.{u}).Subcomplex) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : s ∈ S.obj (op ⦋m⦌)) : Δ[m] ⟶ S :=
  Subcomplex.lift (yonedaEquiv.symm s) (by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact h)

/-- `liftOfMem` lies over the simplex. -/
theorem liftOfMem_ι (S : (finPointedNerve.{u}).Subcomplex) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : s ∈ S.obj (op ⦋m⦌)) : liftOfMem S s h ≫ S.ι = yonedaEquiv.symm s := rfl

/-- A square into a simplicial subset of `N(Fin∗)` over a simplex lying in it has a lift. -/
theorem hasLift_of_mem (S : (finPointedNerve.{u}).Subcomplex) {A : SSet.{u}} {m : ℕ}
    {j : A ⟶ Δ[m]} {σ : A ⟶ S} {s : finPointedNerve.{u} _⦋m⦌}
    (sq : CommSq σ j S.ι (yonedaEquiv.symm s)) (h : s ∈ S.obj (op ⦋m⦌)) : sq.HasLift :=
  ⟨⟨{ l := liftOfMem S s h
      fac_left := by rw [← cancel_mono S.ι, Category.assoc, liftOfMem_ι, ← sq.w]
      fac_right := liftOfMem_ι _ _ _ }⟩⟩

/-- A map of simplicial subsets over `τ` sends simplices of the source into the target. -/
theorem app_mem {X Y : SSet.{u}} {S : X.Subcomplex} {B : Y.Subcomplex} {σ : (B : SSet.{u}) ⟶ S}
    {τ : Y ⟶ X} (w : σ ≫ S.ι = B.ι ≫ τ) {d : SimplexCategoryᵒᵖ} (t : Y.obj d)
    (ht : t ∈ B.obj d) : τ.app d t ∈ S.obj d := by
  have e : τ.app d t = (σ.app d ⟨t, ht⟩).1 := (congrArg (fun φ => φ.app d ⟨t, ht⟩) w).symm
  rw [e]
  exact (σ.app d _).2

/-- An arrow of a simplex whose edge lies in the subset is a map of `W`. -/
theorem arrow_of_mem {m : ℕ} {s : finPointedNerve.{u} _⦋m⦌} {a b : Fin (m + 1)}
    (hab : a ≤ b) (h : (yonedaEquiv.symm s).app _ (stdSimplex.edge m a b hab) ∈
      (arrowsSubcomplex W).obj (op ⦋1⦌)) : W (s.down.map (homOfLE hab)) :=
  hom_of_mem_one h

/-- The arrow `0 → 2` of a 2-simplex of `N(Fin∗)` is the composite. -/
theorem arrow_comp {s : finPointedNerve.{u} _⦋2⦌} :
    s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  exact s.down.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- A 2-simplex whose three arrows are maps of `W` lies in the subset. -/
theorem mem_two (hid : ∀ a : FinPointed, W (𝟙 a)) {s : finPointedNerve.{u} _⦋2⦌}
    (h01 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))))
    (h12 : W (s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))))
    (h02 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))) :
    s ∈ (arrowsSubcomplex W).obj (op ⦋2⦌) := by
  refine mem_of_arrows hid _ ?_
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals try exact h01
  all_goals try exact h12
  all_goals try exact h02
  all_goals exact absurd hab (by decide)

/-- A simplex of dimension `≥ 3` whose horn lies in the subset lies in the subset. -/
theorem mem_of_horn (hid : ∀ a : FinPointed, W (𝟙 a)) {n : ℕ} {k : Fin (n + 4)}
    {σ : (Λ[n + 3, k] : SSet.{u}) ⟶ arrowsSubcomplex.{u} W} {s : finPointedNerve.{u} _⦋n + 3⦌}
    (w : σ ≫ (arrowsSubcomplex W).ι = Λ[n + 3, k].ι ≫ yonedaEquiv.symm s) :
    s ∈ (arrowsSubcomplex W).obj (op ⦋n + 3⦌) :=
  mem_of_arrows hid _ fun a b hab => arrow_of_mem hab.le
    (app_mem w _ (horn.edge (n + 3) k a b hab.le (Finset.card_le_three.trans (by omega))).2)

/-- A simplex of dimension `≥ 2` whose boundary lies in the subset lies in the subset. -/
theorem mem_of_boundary (hid : ∀ a : FinPointed, W (𝟙 a)) {k : ℕ}
    {σ : (∂Δ[k + 2] : SSet.{u}) ⟶ arrowsSubcomplex.{u} W} {s : finPointedNerve.{u} _⦋k + 2⦌}
    (w : σ ≫ (arrowsSubcomplex W).ι = ∂Δ[k + 2].ι ≫ yonedaEquiv.symm s) :
    s ∈ (arrowsSubcomplex W).obj (op ⦋k + 2⦌) :=
  mem_of_arrows hid _ fun a b hab => arrow_of_mem hab.le
    (app_mem w _ (by rw [boundary_obj_eq_univ 1 (k + 2)]; trivial))

/-- The arrows of a 2-simplex that a horn `Λ[2, k] ⟶ arrowsSubcomplex W` contains are maps of
`W`. -/
theorem arrow_of_horn_two {k : Fin 3} {σ : (Λ[2, k] : SSet.{u}) ⟶ arrowsSubcomplex.{u} W}
    {s : finPointedNerve.{u} _⦋2⦌}
    (w : σ ≫ (arrowsSubcomplex W).ι = Λ[2, k].ι ≫ yonedaEquiv.symm s)
    (a b : Fin 3) (hab : a ≤ b) (H : Finset.card {k, a, b} ≤ 2) :
    W (s.down.map (homOfLE hab)) :=
  arrow_of_mem hab (app_mem w _ (horn.edge 2 k a b hab H).2)

/-- The inclusion of `arrowsSubcomplex W` into `N(Fin∗)` is an inner fibration, if `W` contains
the identities and is closed under composition. -/
theorem innerFibrations_ι (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    innerFibrations (arrowsSubcomplex.{u} W).ι := by
  intro _ _ _ hh
  obtain @⟨n, i, h0, hn⟩ := hh
  refine ⟨fun {_ τ} sq => ?_⟩
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
  refine hasLift_of_mem _ sq ?_
  rcases n with _ | n
  · obtain rfl : i = 1 := by
      rw [Fin.lt_def] at h0 hn
      exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero] at h0 hn; simp; omega)
    have h01 := arrow_of_horn_two sq.w 0 1 (by decide) (by decide)
    have h12 := arrow_of_horn_two sq.w 1 2 (by decide) (by decide)
    exact mem_two hid h01 h12 (by rw [arrow_comp]; exact hcomp _ _ h01 h12)
  · exact mem_of_horn hid sq.w

/-- An edge `e` of `arrowsSubcomplex W` is coCartesian over `N(Fin∗)` if `W` can be cancelled
along it: a 2-simplex of `N(Fin∗)` with first edge `e` and long edge in `W` has its last edge in
`W`. -/
theorem isCocartesianEdge_ι (hid : ∀ a : FinPointed, W (𝟙 a))
    (e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌)
    (hcancel : ∀ s : finPointedNerve.{u} _⦋2⦌,
      (yonedaEquiv.symm s).app _ (stdSimplex.edge 2 0 1 (by decide)) = e.1 →
        W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))) →
          W (s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))) :
    IsCocartesianEdge (arrowsSubcomplex W).ι e := by
  intro n σ τ he sq
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
  refine hasLift_of_mem _ sq ?_
  rcases n with _ | n
  · have h01 := arrow_of_horn_two sq.w 0 1 (by decide) (by decide)
    have h02 := arrow_of_horn_two sq.w 0 2 (by decide) (by decide)
    refine mem_two hid h01 (hcancel s ?_ h02) h02
    have h1 := congrArg (fun φ => φ.app _ (horn.edge (0 + 2) 0 0 1 (Fin.zero_le _) (by decide)))
      sq.w
    exact h1.symm.trans (congrArg Subtype.val he)
  · exact mem_of_horn hid sq.w

/-- Cancellation along a 2-simplex, from cancellation of maps: if `f ≫ g ∈ W` implies `g ∈ W`
for every `f` in a class `P`, then a 2-simplex whose first edge is in `P` and whose long edge is
in `W` has its last edge in `W`. -/
theorem cancel_of_simplex {P : MorphismProperty FinPointed}
    (hP : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), P f → W (f ≫ g) → W g)
    (x : finPointedNerve.{u} _⦋1⦌) (hx : P x.down.hom) (s : finPointedNerve.{u} _⦋2⦌)
    (hs : (yonedaEquiv.symm s).app _ (stdSimplex.edge 2 0 1 (by decide)) = x)
    (h02 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))) :
    W (s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) := by
  subst hs
  rw [arrow_comp] at h02
  exact hP _ _ hx h02

/-- The object of a vertex of `N(Fin∗)` that is `⟨n⟩`. -/
theorem obj_zero_eq {x : finPointedNerve.{u} _⦋0⦌} {n : ℕ}
    (h : x = ULift.up (ComposableArrows.mk₀ (FinPointed.of n))) :
    x.down.obj 0 = FinPointed.of n := by
  subst h; rfl

/-- `mk₁` is injective on arrows. -/
theorem mk₁_inj {a b : FinPointed} {f f' : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') : f = f' :=
  eq_of_heq (congr_arg_heq (fun F : ComposableArrows FinPointed 1 => F.hom) h)

/-- An arrow `f₀ : a₀ → ⟨n⟩` lies in `W` if `W` is closed under the Segal condition at `⟨n⟩` and
there are 2-simplices of `N(Fin∗)` with first edge `f₀`, last edge `ρⁱ` and long edge in `W`. -/
theorem of_legs {n : ℕ}
    (hsegal : ∀ {a : FinPointed} (f : a ⟶ FinPointed.of n),
      (∀ i, W (f ≫ FinPointed.proj n i)) → W f)
    {a₀ : FinPointed} {f₀ : a₀ ⟶ FinPointed.of n} (t : Fin n → finPointedNerve.{u} _⦋2⦌)
    (E2 : ∀ i, finPointedNerve.δ 2 (t i) = ULift.up (ComposableArrows.mk₁ f₀))
    (E12 : ∀ i, (yonedaEquiv.symm (t i)).app _ (stdSimplex.edge 2 1 2 (by decide)) =
      ULift.up (ComposableArrows.mk₁ (FinPointed.proj n i)))
    (I02 : ∀ i, W ((t i).down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))) : W f₀ := by
  refine hsegal _ fun i => ?_
  have e2 := E2 i
  have e12 := E12 i
  have i02 := I02 i
  generalize t i = t' at e2 e12 i02
  rcases t' with ⟨t'⟩
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t'
  have e2' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f₀ := by
    have := congrArg ULift.down e2
    rwa [show (finPointedNerve.δ 2 (ULift.up (ComposableArrows.mk₂ f g))).down =
      (nerve FinPointed).δ 2 (ComposableArrows.mk₂ f g) from rfl, nerve.δ₂_two] at this
  obtain rfl : a = a₀ := congrArg (fun F => F.obj 0) e2'
  obtain rfl : b = FinPointed.of n := congrArg (fun F => F.obj 1) e2'
  obtain rfl : c = FinPointed.of 1 :=
    congrArg (fun F : finPointedNerve.{u} _⦋1⦌ => F.down.obj 1) e12
  obtain rfl := mk₁_inj e2'
  obtain rfl : g = FinPointed.proj _ i :=
    eq_of_heq (congr_arg_heq (fun F : finPointedNerve.{u} _⦋1⦌ => F.down.hom) e12)
  exact i02

/-- The Segal lifting problems at `⟨n⟩` of dimension `k` can be solved in `arrowsSubcomplex W`, if
`W` contains the identities and, in the lowest dimension `k = 0`, a map into `⟨n⟩` lies in `W`
whenever its composites with the `ρⁱ` do: for a vertex `x` over `⟨n⟩` and edges `e i` out of it
over the `ρⁱ`, a compatible family made of a boundary `∂Δ[k + 1]` ending at `x` and of horns
`Λ[k + 2, k + 2]` ending with `e i`, lying over simplices of `N(Fin∗)`, can be filled. -/
theorem exists_fill (hid : ∀ a : FinPointed, W (𝟙 a)) {n : ℕ} (k : ℕ)
    (hsegal : k = 0 → ∀ {a : FinPointed} (f : a ⟶ FinPointed.of n),
      (∀ i, W (f ≫ FinPointed.proj n i)) → W f)
    (x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌)
    (e : Fin n → (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌)
    (hx : x.1 = ULift.up (ComposableArrows.mk₀ (FinPointed.of n)))
    (he : ∀ i, (e i).1 = ULift.up (ComposableArrows.mk₁ (FinPointed.proj n i))) :
    ∀ (ω₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ (arrowsSubcomplex.{u} W : SSet.{u}))
      (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶
        (arrowsSubcomplex.{u} W : SSet.{u})))
      (τ₀ : Δ[k + 1] ⟶ finPointedNerve.{u}) (τ : Fin n → (Δ[k + 2] ⟶ finPointedNerve.{u})),
      (∀ v : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌,
        v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) → ω₀.app _ v = x) →
      (∀ i, (σ i).app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
        (Fin.last (k + 2)) (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (by omega))) = e i) →
      (∀ i m (s : (∂Δ[k + 1] : SSet.{u}).obj m)
        (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj m),
        t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → (σ i).app m t = ω₀.app m s) →
      ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ (arrowsSubcomplex W).ι →
      (∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i = σ i ≫ (arrowsSubcomplex W).ι) →
      (∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ τ i = τ₀) →
      ∃ ω : Δ[k + 1] ⟶ (arrowsSubcomplex.{u} W : SSet.{u}), ∂Δ[k + 1].ι ≫ ω = ω₀ ∧
        ω ≫ (arrowsSubcomplex W).ι = τ₀ ∧ ∀ i, ∃ σ' : Δ[k + 2] ⟶
          (arrowsSubcomplex.{u} W : SSet.{u}),
          Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧ σ' ≫ (arrowsSubcomplex W).ι = τ i ∧
            stdSimplex.δ (Fin.last (k + 2)) ≫ σ' = ω := by
  intro ω₀ σ τ₀ τ hxv hev _ hb hτ hf
  obtain ⟨s₀, rfl⟩ := yonedaEquiv.symm.surjective τ₀
  have w : ∀ i, σ i ≫ (arrowsSubcomplex W).ι =
      Λ[k + 2, Fin.last (k + 2)].ι ≫ yonedaEquiv.symm (SSet.yonedaEquiv (τ i)) := fun i => by
    rw [Equiv.symm_apply_apply]; exact (hτ i).symm
  have E2 : ∀ i, finPointedNerve.δ (Fin.last (k + 2)) (SSet.yonedaEquiv (τ i)) = s₀ := fun i => by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg yonedaEquiv (hf i)).trans (Equiv.apply_symm_apply _ _)
  have hs₀ : s₀ ∈ (arrowsSubcomplex W).obj (op ⦋k + 1⦌) := by
    rcases k with _ | k
    · refine (mem_one_iff hid s₀).2 ?_
      let v : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 1, by rw [boundary_obj_eq_univ 0 1]; trivial⟩
      have hv := congrArg (fun φ => φ.app _ v) hb
      have hn : s₀.down.obj 1 = FinPointed.of n :=
        obj_zero_eq ((hv.trans
          (congrArg (fun y => (arrowsSubcomplex W).ι.app _ y) (hxv v rfl))).trans hx)
      rcases s₀ with ⟨s₀⟩
      obtain ⟨a₀, b₀, f₀, rfl⟩ := ComposableArrows.mk₁_surjective s₀
      obtain rfl : b₀ = FinPointed.of n := hn
      refine of_legs (hsegal rfl) (fun i => SSet.yonedaEquiv (τ i)) E2 (fun i => ?_)
        (fun i => arrow_of_horn_two (w i) 0 2 (by decide) (by decide))
      have h1 := congrArg (fun φ => φ.app _ (horn.edge (0 + 2) (Fin.last (0 + 2))
        (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2)) (Fin.le_last _) (by decide))) (hτ i)
      rw [Equiv.symm_apply_apply]
      exact h1.trans ((congrArg (fun y => (arrowsSubcomplex W).ι.app _ y) (hev i)).trans (he i))
    · exact mem_of_boundary hid hb.symm
  have hsi : ∀ i, SSet.yonedaEquiv (τ i) ∈ (arrowsSubcomplex W).obj (op ⦋k + 2⦌) := fun i => by
    rcases k with _ | k
    · have h01 : W ((SSet.yonedaEquiv (τ i)).down.map
          (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
        rw [← E2 i] at hs₀
        exact hom_of_mem_one hs₀
      exact mem_two hid h01 (arrow_of_horn_two (w i) 1 2 (by decide) (by decide))
        (arrow_of_horn_two (w i) 0 2 (by decide) (by decide))
    · exact mem_of_horn hid (w i)
  refine ⟨liftOfMem _ s₀ hs₀, ?_, liftOfMem_ι _ _ _, fun i =>
    ⟨liftOfMem _ _ (hsi i), ?_, ?_, ?_⟩⟩
  · rw [← cancel_mono (arrowsSubcomplex W).ι, Category.assoc, liftOfMem_ι, hb]
  · rw [← cancel_mono (arrowsSubcomplex W).ι, Category.assoc, liftOfMem_ι,
      Equiv.symm_apply_apply, hτ i]
  · rw [liftOfMem_ι, Equiv.symm_apply_apply]
  · rw [← cancel_mono (arrowsSubcomplex W).ι, Category.assoc, liftOfMem_ι, liftOfMem_ι,
      Equiv.symm_apply_apply, hf i]

/-- A map into `N(Fin∗)` from a simplicial subset `K` of a simplex lands in `arrowsSubcomplex W`
if the arrows of the simplex along the simplices of `K` lie in `W`. -/
theorem range_le {m : ℕ} (K : (Δ[m] : SSet.{u}).Subcomplex) (s : finPointedNerve.{u} _⦋m⦌)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (y : (Δ[m] : SSet.{u}).obj d), y ∈ K.obj d →
      ∀ (i j : Fin (d.unop.len + 1)) (hij : i ≤ j),
        W (s.down.map (homOfLE ((stdSimplex.objEquiv y).toOrderHom.monotone hij)))) :
    Subcomplex.range (K.ι ≫ yonedaEquiv.symm s) ≤ arrowsSubcomplex W := by
  rintro d _ ⟨y, rfl⟩ i j hij
  exact h d y.1 y.2 i j hij

/-- An arrow `a → b` of a simplex with `a = b` is an identity, hence in `W`. -/
theorem map_of_eq (hid : ∀ a : FinPointed, W (𝟙 a)) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    {a b : Fin (m + 1)} (hab : a ≤ b) (h : a = b) : W (s.down.map (homOfLE hab)) := by
  subst h
  rw [show s.down.map (homOfLE hab) = 𝟙 _ from s.down.map_id a]
  exact hid _

/-- A simplex of `∂Δ[1]` is constant. -/
theorem eq_of_mem_boundary_one {d : SimplexCategoryᵒᵖ} {y : (Δ[1] : SSet.{u}).obj d}
    (hy : y ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d) {i j : Fin (d.unop.len + 1)}
    (hij : i ≤ j) :
    (stdSimplex.objEquiv y).toOrderHom i = (stdSimplex.objEquiv y).toOrderHom j := by
  by_contra hne
  have hlt := Fin.lt_def.1
    (lt_of_le_of_ne ((stdSimplex.objEquiv y).toOrderHom.monotone hij) hne)
  have hq : ((stdSimplex.objEquiv y).toOrderHom j : ℕ) < 2 :=
    ((stdSimplex.objEquiv y).toOrderHom j).isLt
  have h0 : (stdSimplex.objEquiv y).toOrderHom i = (0 : Fin 2) :=
    Fin.ext (by change (_ : ℕ) = 0; omega)
  have h1 : (stdSimplex.objEquiv y).toOrderHom j = (1 : Fin 2) :=
    Fin.ext (by change (_ : ℕ) = 1; omega)
  refine hy fun c => ?_
  fin_cases c
  · exact ⟨i, h0⟩
  · exact ⟨j, h1⟩

/-- No simplex of `Λ[2, 2]` contains the edge from `0` to `1`. -/
theorem not_of_mem_horn_two_two {d : SimplexCategoryᵒᵖ} {y : (Δ[2] : SSet.{u}).obj d}
    (hy : y ∈ (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).obj d) (i j : Fin (d.unop.len + 1)) :
    ¬ ((stdSimplex.objEquiv y).toOrderHom i = 0 ∧ (stdSimplex.objEquiv y).toOrderHom j = 1) := by
  rintro ⟨h0, h1⟩
  refine hy (Set.eq_univ_of_forall fun c => ?_)
  fin_cases c
  · exact Or.inl ⟨i, h0⟩
  · exact Or.inl ⟨j, h1⟩
  · exact Or.inr rfl

/-- The arrows of a 2-simplex other than `0 → 1` lie in `W` as soon as `0 → 2` and `1 → 2` do. -/
theorem map_of_ne (hid : ∀ a : FinPointed, W (𝟙 a)) (s : finPointedNerve.{u} _⦋2⦌)
    (h02 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))))
    (h12 : W (s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))))
    {a b : Fin 3} (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = 1)) : W (s.down.map (homOfLE hab)) := by
  fin_cases a <;> fin_cases b
  · exact map_of_eq hid s _ rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · exact h02
  · exact absurd hab (by decide)
  · exact map_of_eq hid s _ rfl
  · exact h12
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact map_of_eq hid s _ rfl

/-- The last edge of the 2-simplex of `N(Fin∗)` made of two composable maps is the second map. -/
theorem edge_mk₂ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) :
    ((yonedaEquiv (X := finPointedNerve.{u})).symm (ULift.up (ComposableArrows.mk₂ f g))).app _
      (stdSimplex.edge 2 1 2 (by decide)) = ULift.up (ComposableArrows.mk₁ g) := by
  apply ULift.ext
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- Conversely to `exists_fill`: if the Segal lifting problems of the lowest dimension at a
vertex `x` over `⟨n⟩`, with edges `e i` out of it over the `ρⁱ`, can be solved in
`arrowsSubcomplex W`, then a map `f` into `⟨n⟩` lies in `W` whenever its composites with the `ρⁱ`
do. The lifting problem is made of the two end points of `f` and of the horns with edges
`f ≫ ρⁱ` and `ρⁱ`. -/
theorem of_fill_zero (hid : ∀ a : FinPointed, W (𝟙 a)) {n : ℕ}
    (x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌)
    (e : Fin n → (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌)
    (hx : x.1 = ULift.up (ComposableArrows.mk₀ (FinPointed.of n)))
    (he : ∀ i, (e i).1 = ULift.up (ComposableArrows.mk₁ (FinPointed.proj n i)))
    (hfill : ∀ (ω₀ : (∂Δ[0 + 1] : SSet.{u}) ⟶ (arrowsSubcomplex.{u} W : SSet.{u}))
      (σ : Fin n → ((Λ[0 + 2, Fin.last (0 + 2)] : SSet.{u}) ⟶
        (arrowsSubcomplex.{u} W : SSet.{u})))
      (τ₀ : Δ[0 + 1] ⟶ finPointedNerve.{u}) (τ : Fin n → (Δ[0 + 2] ⟶ finPointedNerve.{u})),
      (∀ v : (∂Δ[0 + 1] : SSet.{u}) _⦋0⦌,
        v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (0 + 1)) → ω₀.app _ v = x) →
      (∀ i, (σ i).app _ (horn.edge (0 + 2) (Fin.last (0 + 2)) (Fin.last (0 + 1)).castSucc
        (Fin.last (0 + 2)) (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (by omega))) = e i) →
      (∀ i m (s : (∂Δ[0 + 1] : SSet.{u}).obj m)
        (t : (Λ[0 + 2, Fin.last (0 + 2)] : SSet.{u}).obj m),
        t.1 = (stdSimplex.δ (Fin.last (0 + 2))).app m s.1 → (σ i).app m t = ω₀.app m s) →
      ∂Δ[0 + 1].ι ≫ τ₀ = ω₀ ≫ (arrowsSubcomplex W).ι →
      (∀ i, Λ[0 + 2, Fin.last (0 + 2)].ι ≫ τ i = σ i ≫ (arrowsSubcomplex W).ι) →
      (∀ i, stdSimplex.δ (Fin.last (0 + 2)) ≫ τ i = τ₀) →
      ∃ ω : Δ[0 + 1] ⟶ (arrowsSubcomplex.{u} W : SSet.{u}), ∂Δ[0 + 1].ι ≫ ω = ω₀ ∧
        ω ≫ (arrowsSubcomplex W).ι = τ₀ ∧ ∀ i, ∃ σ' : Δ[0 + 2] ⟶
          (arrowsSubcomplex.{u} W : SSet.{u}),
          Λ[0 + 2, Fin.last (0 + 2)].ι ≫ σ' = σ i ∧ σ' ≫ (arrowsSubcomplex W).ι = τ i ∧
            stdSimplex.δ (Fin.last (0 + 2)) ≫ σ' = ω)
    {a : FinPointed} (f : a ⟶ FinPointed.of n) (hf : ∀ i, W (f ≫ FinPointed.proj n i)) :
    W f := by
  let s₀ : finPointedNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)
  let t : Fin n → finPointedNerve.{u} _⦋2⦌ := fun i =>
    ULift.up (ComposableArrows.mk₂ f (FinPointed.proj n i))
  have hρ : ∀ i, W (FinPointed.proj n i) := fun i => by
    have h := hom_of_mem_one (e i).2
    rw [he i] at h
    exact h
  have h₀ : Subcomplex.range ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm s₀) ≤
      arrowsSubcomplex W :=
    range_le _ _ fun d y hy i j hij => map_of_eq hid _ _ (eq_of_mem_boundary_one hy hij)
  have hσ : ∀ i, Subcomplex.range ((Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫
      yonedaEquiv.symm (t i)) ≤ arrowsSubcomplex W := fun i =>
    range_le _ _ fun d y hy a b hab =>
      map_of_ne hid (t i) (hf i) (hρ i) _ (not_of_mem_horn_two_two hy a b)
  have hδ : ∀ i, stdSimplex.δ (2 : Fin 3) ≫ yonedaEquiv.symm (t i) = yonedaEquiv.symm s₀ :=
    fun i => by
      apply yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg ULift.up (nerve.δ₂_two (ComposableArrows.mk₂ f (FinPointed.proj n i)))
  have hv : ∀ v : (∂Δ[0 + 1] : SSet.{u}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (0 + 1)) →
        (Subcomplex.lift _ h₀).app _ v = x := fun v hv => by
    apply Subtype.ext
    rw [hx]
    change (yonedaEquiv.symm s₀).app _ v.1 = _
    rw [hv]
    rfl
  have hedge : ∀ i, (Subcomplex.lift _ (hσ i)).app _ (horn.edge (0 + 2) (Fin.last (0 + 2))
      (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2)) (Fin.le_last _) (by decide)) = e i :=
    fun i => by
      apply Subtype.ext
      rw [he i]
      exact edge_mk₂ f (FinPointed.proj n i)
  have hface : ∀ i m (s' : (∂Δ[0 + 1] : SSet.{u}).obj m)
      (t' : (Λ[0 + 2, Fin.last (0 + 2)] : SSet.{u}).obj m),
      t'.1 = (stdSimplex.δ (Fin.last (0 + 2))).app m s'.1 →
        (Subcomplex.lift _ (hσ i)).app m t' = (Subcomplex.lift _ h₀).app m s' :=
    fun i m s' t' ht => by
      apply Subtype.ext
      change (yonedaEquiv.symm (t i)).app m t'.1 = (yonedaEquiv.symm s₀).app m s'.1
      rw [ht, ← hδ i]
      rfl
  obtain ⟨ω, -, hω, -⟩ := hfill (Subcomplex.lift _ h₀) (fun i => Subcomplex.lift _ (hσ i))
    (yonedaEquiv.symm s₀) (fun i => yonedaEquiv.symm (t i)) hv hedge hface rfl (fun i => rfl) hδ
  have hm : s₀ ∈ (arrowsSubcomplex W).obj (op ⦋1⦌) := by
    have h1 := congrArg yonedaEquiv hω
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    exact (yonedaEquiv ω).2
  exact hom_of_mem_one hm

/-- The first edge of the 2-simplex of `N(Fin∗)` made of two composable maps is the first map. -/
theorem edge_mk₂_zero_one {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) :
    ((yonedaEquiv (X := finPointedNerve.{u})).symm (ULift.up (ComposableArrows.mk₂ f g))).app _
      (stdSimplex.edge 2 0 1 (by decide)) = ULift.up (ComposableArrows.mk₁ f) := by
  apply ULift.ext
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- No simplex of `Λ[2, 0]` contains the edge from `1` to `2`. -/
theorem not_of_mem_horn_two_zero {d : SimplexCategoryᵒᵖ} {y : (Δ[2] : SSet.{u}).obj d}
    (hy : y ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj d) (i j : Fin (d.unop.len + 1)) :
    ¬ ((stdSimplex.objEquiv y).toOrderHom i = 1 ∧ (stdSimplex.objEquiv y).toOrderHom j = 2) := by
  rintro ⟨h1, h2⟩
  refine hy (Set.eq_univ_of_forall fun c => ?_)
  fin_cases c
  · exact Or.inr rfl
  · exact Or.inl ⟨i, h1⟩
  · exact Or.inl ⟨j, h2⟩

/-- The arrows of a 2-simplex other than `1 → 2` lie in `W` as soon as `0 → 1` and `0 → 2` do. -/
theorem map_of_ne_one_two (hid : ∀ a : FinPointed, W (𝟙 a)) (s : finPointedNerve.{u} _⦋2⦌)
    (h01 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))))
    (h02 : W (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))))
    {a b : Fin 3} (hab : a ≤ b) (hne : ¬ (a = 1 ∧ b = 2)) : W (s.down.map (homOfLE hab)) := by
  fin_cases a <;> fin_cases b
  · exact map_of_eq hid s _ rfl
  · exact h01
  · exact h02
  · exact absurd hab (by decide)
  · exact map_of_eq hid s _ rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact map_of_eq hid s _ rfl

/-- Conversely to `isCocartesianEdge_ι`: along a coCartesian edge of `arrowsSubcomplex W` over a
map `g`, the class `W` can be cancelled. The lifting problem is the horn with edges `g` and
`g ≫ h`, over the 2-simplex of `g` and `h`. -/
theorem cancel_of_isCocartesianEdge (hid : ∀ a : FinPointed, W (𝟙 a)) {a b : FinPointed}
    (g : a ⟶ b) (e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌)
    (he : e.1 = ULift.up (ComposableArrows.mk₁ g))
    (hc : IsCocartesianEdge (arrowsSubcomplex W).ι e) {c : FinPointed} (h : b ⟶ c)
    (hgh : W (g ≫ h)) : W h := by
  let t : finPointedNerve.{u} _⦋2⦌ := ULift.up (ComposableArrows.mk₂ g h)
  have hg : W g := by
    have h1 := hom_of_mem_one e.2
    rw [he] at h1
    exact h1
  have hσ : Subcomplex.range ((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫
      yonedaEquiv.symm t) ≤ arrowsSubcomplex W :=
    range_le _ _ fun d y hy i j hij =>
      map_of_ne_one_two hid t hg hgh _ (not_of_mem_horn_two_zero hy i j)
  have hedge : (Subcomplex.lift _ hσ).app _
      (horn.edge (0 + 2) 0 0 1 (Fin.zero_le _) (by decide)) = e := by
    apply Subtype.ext
    rw [he]
    exact edge_mk₂_zero_one g h
  obtain ⟨⟨l⟩⟩ := hc 0 (Subcomplex.lift _ hσ) (yonedaEquiv.symm t) hedge ⟨rfl⟩
  have hm : t ∈ (arrowsSubcomplex W).obj (op ⦋2⦌) := by
    have h1 := congrArg yonedaEquiv l.fac_right
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    exact (yonedaEquiv l.l).2
  exact hm 1 2 (by decide)

end arrowsSubcomplex

end SSet

namespace CategoryTheory.FinPointed

/-- Identities of `Fin∗` are inert. -/
theorem inert_id (a : FinPointed) : inert (𝟙 a) :=
  fun j => ⟨some j, rfl, fun _ h => h⟩

/-- Inert maps of `Fin∗` are closed under composition. -/
theorem inert_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : inert f)
    (hg : inert g) : inert (f ≫ g) := by
  intro j
  obtain ⟨y, hy, hy'⟩ := hg j
  rcases y with _ | k
  · exact absurd (g.hom.map_point.symm.trans hy) (by simp)
  obtain ⟨x, hx, hx'⟩ := hf k
  refine ⟨x, ?_, fun x' h => hx' x' (hy' _ h)⟩
  change g.hom.toFun (f.hom.toFun x) = some j
  rw [hx, hy]

/-- If `f` and `f ≫ g` are inert, so is `g`. -/
theorem inert_of_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : inert f)
    (hfg : inert (f ≫ g)) : inert g := by
  intro j
  obtain ⟨x, hx, hx'⟩ := hfg j
  refine ⟨f.hom.toFun x, hx, fun y hy => ?_⟩
  rcases y with _ | k
  · exact absurd (g.hom.map_point.symm.trans hy) (by simp)
  obtain ⟨x', hx'', -⟩ := hf k
  have : x' = x := hx' x' (by change g.hom.toFun (f.hom.toFun x') = _; rw [hx'']; exact hy)
  rw [← hx'', this]

/-- `ρⁱ(y) = 1` exactly when `y = i`. -/
theorem bind_proj_eq {n : ℕ} (y : Option (Fin n)) (i : Fin n) :
    (y.bind fun j => if j = i then some (0 : Fin 1) else none) = some 0 ↔ y = some i := by
  rcases y with _ | k <;> simp

/-- A map `f` into `⟨n⟩` is inert if every `f ≫ ρⁱ` is inert. -/
theorem inert_of_comp_proj {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n)
    (h : ∀ i, inert (f ≫ proj n i)) : inert f := by
  intro j
  obtain ⟨x, hx, hx'⟩ := h j 0
  refine ⟨x, (bind_proj_eq _ _).1 hx, fun x' h' => hx' x' ((bind_proj_eq _ _).2 h')⟩

/-- The maps `ρⁱ : ⟨n⟩ → ⟨1⟩` are inert. -/
theorem inert_proj (n : ℕ) (i : Fin n) : inert (proj n i) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨some i, (bind_proj_eq _ _).2 rfl, fun y hy => (bind_proj_eq _ _).1 hy⟩

/-- Identities of `Fin∗` are idle. -/
theorem idle_id (a : FinPointed) : idle (𝟙 a) :=
  fun _ _ _ h h' => h.trans h'.symm

/-- Idle maps of `Fin∗` are closed under composition. -/
theorem idle_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : idle f) (hg : idle g) :
    idle (f ≫ g) := by
  intro j i i' h h'
  have e : f.hom.toFun i = f.hom.toFun i' := hg j _ _ h h'
  rcases hk : f.hom.toFun i with _ | k
  · have h1 : g.hom.toFun (f.hom.toFun i) = some j := h
    rw [hk] at h1
    exact absurd (g.hom.map_point.symm.trans h1) (by simp)
  · exact hf k i i' hk (e ▸ hk)

/-- Inert maps are idle. -/
theorem idle_of_inert {a b : FinPointed} (f : a ⟶ b) (hf : inert f) : idle f :=
  fun j _ _ h h' => (hf j).unique h h'

/-- If `f` is inert and `f ≫ g` is idle, then `g` is idle. -/
theorem idle_of_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : inert f)
    (hfg : idle (f ≫ g)) : idle g := by
  intro j y y' hy hy'
  rcases y with _ | k
  · exact absurd (g.hom.map_point.symm.trans hy) (by simp)
  rcases y' with _ | k'
  · exact absurd (g.hom.map_point.symm.trans hy') (by simp)
  obtain ⟨x, hx, -⟩ := hf k
  obtain ⟨x', hx', -⟩ := hf k'
  have : x = x' := hfg j x x'
    (by change g.hom.toFun (f.hom.toFun x) = _; rw [hx]; exact hy)
    (by change g.hom.toFun (f.hom.toFun x') = _; rw [hx']; exact hy')
  rw [← hx, ← hx', this]

/-- A map `f` into `⟨n⟩` is idle if every `f ≫ ρⁱ` is idle. -/
theorem idle_of_comp_proj {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n)
    (h : ∀ i, idle (f ≫ proj n i)) : idle f :=
  fun j x x' hx hx' => h j 0 x x'
    (by change (f.hom.toFun x).bind _ = _; exact (bind_proj_eq _ _).2 hx)
    (by change (f.hom.toFun x').bind _ = _; exact (bind_proj_eq _ _).2 hx')

/-- The maps of `Fin∗` that are inert or send everything to the base point. This class contains
the inert maps, is closed under composition and can be cancelled along inert maps, but it is not
closed under the Segal condition (`not_inertOrZero_single`). -/
def inertOrZero : MorphismProperty FinPointed := fun _ _ f =>
  inert f ∨ ∀ x, f.hom.toFun x = none

/-- `inertOrZero` is closed under composition. -/
theorem inertOrZero_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : inertOrZero f)
    (hg : inertOrZero g) : inertOrZero (f ≫ g) := by
  rcases hf with hf | hf
  · rcases hg with hg | hg
    · exact Or.inl (inert_comp f g hf hg)
    · exact Or.inr fun x => hg _
  · refine Or.inr fun x => ?_
    change g.hom.toFun (f.hom.toFun x) = none
    rw [hf x]
    exact g.hom.map_point

/-- `inertOrZero` can be cancelled along inert maps. -/
theorem inertOrZero_of_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (hf : inert f)
    (hfg : inertOrZero (f ≫ g)) : inertOrZero g := by
  rcases hfg with hfg | hfg
  · exact Or.inl (inert_of_comp f g hf hfg)
  · refine Or.inr fun y => ?_
    rcases y with _ | k
    · exact g.hom.map_point
    · obtain ⟨x, hx, -⟩ := hf k
      have h1 : g.hom.toFun (f.hom.toFun x) = none := hfg x
      rwa [hx] at h1

/-- The map `⟨1⟩ → ⟨2⟩` onto the first point. -/
def single : of 1 ⟶ of 2 := ofPartial fun _ => some 0

/-- The composites of `single` with `ρ⁰` and `ρ¹` are the identity and the zero map, both in
`inertOrZero`. -/
theorem inertOrZero_single_comp_proj (i : Fin 2) : inertOrZero (single ≫ proj 2 i) := by
  fin_cases i
  · refine Or.inl fun j => ⟨some 0, ?_, fun y hy => ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    · rcases y with _ | k
      · exact absurd hy (by simp [single, ofPartial, proj])
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        rfl
  · refine Or.inr fun x => ?_
    rcases x with _ | k
    · rfl
    · rfl

/-- `single` is neither inert nor zero. -/
theorem not_inertOrZero_single : ¬ inertOrZero single := by
  rintro (h | h)
  · obtain ⟨y, hy, -⟩ := h 1
    rcases y with _ | k
    · exact absurd hy (by simp [single, ofPartial])
    · exact absurd hy (by simp [single, ofPartial])
  · exact absurd (h (some 0)) (by simp [single, ofPartial])

/-- The map `⟨1⟩ → ⟨0⟩` is inert and not active. -/
theorem inert_not_isActive_toZero :
    inert (ofPartial fun _ : Fin 1 => (none : Option (Fin 0))) ∧
      ¬ IsActive (ofPartial fun _ : Fin 1 => (none : Option (Fin 0))) :=
  ⟨fun j => j.elim0, fun h => absurd (h (some 0) rfl) (by simp)⟩

/-- The fold map `⟨2⟩ → ⟨1⟩` is not inert. -/
theorem not_inert_fold : ¬ inert (fold 2) := by
  intro h
  obtain ⟨i, -, hi⟩ := h 0
  have ha : i = some 0 := (hi (some 0) rfl).symm
  have hb : i = some 1 := (hi (some 1) rfl).symm
  rw [ha] at hb
  exact absurd hb (by decide)

/-- An inert map out of `⟨0⟩` ends at `⟨0⟩`. -/
theorem eq_zero_of_inert {a b : FinPointed} (f : a ⟶ b) (hf : inert f) (ha : a = of 0) :
    b = of 0 := by
  subst ha
  by_contra hb
  obtain ⟨y, hy, -⟩ := hf ⟨0, Nat.pos_of_ne_zero hb⟩
  rcases y with _ | t
  · exact absurd (f.hom.map_point.symm.trans hy) (by simp)
  · exact t.elim0

/-- The idle maps of `Fin∗` other than the maps from `⟨0⟩` to a non-zero object. This class
contains the inert maps and is closed under composition and under the Segal condition, but it
cannot be cancelled along the inert map `⟨1⟩ → ⟨0⟩` (`idleAwayFromZero_toZero_comp`,
`not_idleAwayFromZero_zeroTo`). -/
def idleAwayFromZero : MorphismProperty FinPointed := fun a b f =>
  idle f ∧ (a = of 0 → b = of 0)

/-- Identities lie in `idleAwayFromZero`. -/
theorem idleAwayFromZero_id (a : FinPointed) : idleAwayFromZero (𝟙 a) :=
  ⟨idle_id a, id⟩

/-- `idleAwayFromZero` is closed under composition. -/
theorem idleAwayFromZero_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c)
    (hf : idleAwayFromZero f) (hg : idleAwayFromZero g) : idleAwayFromZero (f ≫ g) :=
  ⟨idle_comp f g hf.1 hg.1, fun h => hg.2 (hf.2 h)⟩

/-- Inert maps lie in `idleAwayFromZero`. -/
theorem idleAwayFromZero_of_inert {a b : FinPointed} (f : a ⟶ b) (hf : inert f) :
    idleAwayFromZero f :=
  ⟨idle_of_inert f hf, eq_zero_of_inert f hf⟩

/-- `idleAwayFromZero` is closed under the Segal condition. -/
theorem idleAwayFromZero_of_comp_proj {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n)
    (h : ∀ i, idleAwayFromZero (f ≫ proj n i)) : idleAwayFromZero f :=
  ⟨idle_of_comp_proj f fun i => (h i).1, fun ha => by
    by_contra hn
    exact Nat.one_ne_zero ((h ⟨0, Nat.pos_of_ne_zero hn⟩).2 ha)⟩

/-- `idleAwayFromZero` can be cancelled along an inert map whose target is not `⟨0⟩`. -/
theorem idleAwayFromZero_of_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c)
    (hf : inert f ∧ b ≠ of 0) (hfg : idleAwayFromZero (f ≫ g)) : idleAwayFromZero g :=
  ⟨idle_of_comp f g hf.1 hfg.1, fun h => absurd h hf.2⟩

/-- The composite of the inert map `⟨1⟩ → ⟨0⟩` with a map `⟨0⟩ → ⟨1⟩`, the zero map of `⟨1⟩`,
lies in `idleAwayFromZero`. -/
theorem idleAwayFromZero_toZero_comp (h : of 0 ⟶ of 1) :
    idleAwayFromZero ((ofPartial fun _ : Fin 1 => (none : Option (Fin 0))) ≫ h) := by
  refine ⟨fun j i _ hi _ => ?_, fun h10 => absurd h10 Nat.one_ne_zero⟩
  have hz : ((ofPartial fun _ : Fin 1 => (none : Option (Fin 0))) ≫ h).hom.toFun i = none := by
    rcases i with _ | k
    · exact h.hom.map_point
    · exact h.hom.map_point
  exact absurd (hz.symm.trans hi) (by simp)

/-- A map `⟨0⟩ → ⟨1⟩` does not lie in `idleAwayFromZero`. -/
theorem not_idleAwayFromZero_zeroTo (h : of 0 ⟶ of 1) : ¬ idleAwayFromZero h :=
  fun hh => Nat.one_ne_zero (hh.2 rfl)

end CategoryTheory.FinPointed
