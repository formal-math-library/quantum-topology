import Canon.Lemmas.HigherCat.EdgeExtension

/-!
# Values on paths and arrows along levelwise weak equivalences

Let `φ : S ⟶ T` be a levelwise weak equivalence of simplicial spaces, where the levels of `T` are
Kan complexes. Values in a category of the paths of objects and of the arrows of `S` extend to `T`:
the isomorphisms of the paths extend from the objects of `S` to those of `T`
(`HigherCat.IsWeakEquivalence.exists_extension_isos`), and the morphisms of the arrows, which are
natural for the paths of arrows, extend from the arrows of `S` to those of `T`
(`HigherCat.IsWeakEquivalence.exists_natural_extension`). The laws of identities and composites
hold for `T`, as every point and every triangle of `T` is joined to one of `S` by a path.

## Main results

* `HigherCat.EdgeValues.exists_extension`: the extension of values.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace EdgeValues

variable {S T : SimplicialObject SSet.{u}} {φ : S ⟶ T} {D : Type u} [SmallCategory D]

/-- An edge of arrows gives a commuting square of values. -/
theorem arrow_edge (V : EdgeValues T D) {a a' : (T _⦋1⦌) _⦋0⦌} (e : (T _⦋1⦌).Edge a a')
    {x y x' y' : (T _⦋0⦌) _⦋0⦌} (hx : edgeSource T a = x) (hy : edgeTarget T a = y)
    (hx' : edgeSource T a' = x') (hy' : edgeTarget T a' = y') {p q : (T _⦋0⦌) _⦋1⦌}
    (hp : (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) e.edge = p)
    (hq : (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) e.edge = q) (hp₀ hp₁ hq₀ hq₁) :
    V.arrow x y a hx hy ≫ V.path y y' q hq₀ hq₁ =
      V.path x x' p hp₀ hp₁ ≫ V.arrow x' y' a' hx' hy' := by
  rw [← SimplexCategory.δ_one_eq_const] at hp
  rw [← SimplexCategory.δ_zero_eq_const] at hq
  subst hp hq
  have key : ∀ E b b' (hb : (T _⦋1⦌).δ 1 E = b) (hb' : (T _⦋1⦌).δ 0 E = b') hx hy hx' hy' hp₀ hp₁
      hq₀ hq₁, V.arrow x y b hx hy ≫ V.path y y' ((T.δ 0).app (op ⦋1⦌) E) hq₀ hq₁ =
      V.path x x' ((T.δ 1).app (op ⦋1⦌) E) hp₀ hp₁ ≫ V.arrow x' y' b' hx' hy' := by
    rintro E _ _ rfl rfl hx hy hx' hy' hp₀ hp₁ hq₀ hq₁
    exact V.arrow_path ..
  exact key _ _ _ e.src_eq e.tgt_eq ..

/-- A commuting square, seen through isomorphisms at its corners. -/
theorem square_conj {A B A' B' X Y X' Y' : D} {a : A ⟶ A'} {b : B ⟶ B'} {k : A ≅ X} {k' : A' ≅ X'}
    {l : B ≅ Y} {l' : B' ≅ Y'} {p : X ⟶ X'} {q : Y ⟶ Y'} {m : X ⟶ Y} {m' : X' ⟶ Y'}
    (h₁ : a ≫ k'.hom = k.hom ≫ p) (h₂ : b ≫ l'.hom = l.hom ≫ q) (h₃ : m ≫ q = p ≫ m') :
    a ≫ k'.hom ≫ m' ≫ l'.inv = (k.hom ≫ m ≫ l.inv) ≫ b := by
  have h₄ : l.inv ≫ b = q ≫ l'.inv := by rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂]; simp
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, h₄, reassoc_of% h₃]

/-- A conjugate by isomorphisms that agree with others up to equalities. -/
theorem conj_eqToHom {A A' B B' X Y : D} {k : A ≅ X} {l : B ≅ Y} {h : A' ⟶ X} {h' : B' ⟶ Y}
    (p : A' = A) (q : B = B') (hk : k.hom = eqToHom p.symm ≫ h) (hl : l.hom = eqToHom q ≫ h')
    {m : X ⟶ Y} {n : A ⟶ B} (hn : n = k.hom ≫ m ≫ l.inv) :
    (eqToHom p ≫ n ≫ eqToHom q) ≫ h' = h ≫ m := by
  subst p q hn
  obtain rfl : k.hom = h := by simpa using hk
  obtain rfl : l.hom = h' := by simpa using hl
  simp

/-- Morphisms compose when they do so after isomorphisms. -/
theorem comp_of_squares {X Y Z X' Y' Z' : D} {k : X ⟶ X'} {l : Y ⟶ Y'} {m : Z ⟶ Z'} [Epi k]
    {a : X' ⟶ Y'} {b : Y' ⟶ Z'} {c : X' ⟶ Z'} {a' : X ⟶ Y} {b' : Y ⟶ Z} {c' : X ⟶ Z}
    (ha : k ≫ a = a' ≫ l) (hb : l ≫ b = b' ≫ m) (hc : k ≫ c = c' ≫ m) (h : a' ≫ b' = c') :
    a ≫ b = c := by
  rw [← cancel_epi k, hc, ← h, reassoc_of% ha, hb, Category.assoc]

/-- Values on paths and arrows extend along a levelwise weak equivalence to Kan complexes. -/
theorem exists_extension (U : EdgeValues S D) (hφ : ∀ n, IsWeakEquivalence (φ.app (op ⦋n⦌)))
    (kT : ∀ n, SSet.KanComplex (T _⦋n⦌)) :
    ∃ (V : EdgeValues T D) (h : ∀ x, V.obj ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ≅ U.obj x),
      (∀ x y p h₀ h₁ h₀' h₁', V.path _ _ ((φ.app (op ⦋0⦌)).app (op ⦋1⦌) p) h₀' h₁' ≫ (h y).hom =
        (h x).hom ≫ U.path x y p h₀ h₁) ∧
      ∀ x y a hx hy hx' hy', V.arrow _ _ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a) hx' hy' ≫ (h y).hom =
        (h x).hom ≫ U.arrow x y a hx hy := by
  have := kT 0
  have := kT 1
  have := kT 2
  have iU := U.isIso_path
  obtain ⟨F, f, h, hf, hh⟩ := (hφ 0).exists_extension_isos (obj := U.obj)
    (fun {x y} e => asIso (U.path x y e.edge e.src_eq e.tgt_eq))
    fun {x y z e e' e''} t => U.path_comp t.d₂ t.d₀ t.d₁ _ _ _ _ _ _
  let s : T _⦋1⦌ ⟶ T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let t : T _⦋1⦌ ⟶ T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have nat : ∀ {r : S _⦋1⦌ ⟶ T _⦋0⦌} {q : S _⦋1⦌ ⟶ S _⦋0⦌} (hr : r = q ≫ φ.app (op ⦋0⦌)),
      ∃ k : ∀ b : (S _⦋1⦌) _⦋0⦌, F (r.app _ b) ≅ U.obj (q.app _ b),
        (∀ b, (k b).hom = eqToHom (by rw [hr]; rfl) ≫ (h (q.app _ b)).hom) ∧
        ∀ {b b'} (e : (S _⦋1⦌).Edge b b'), (f (e.map r)).hom ≫ (k b').hom =
          (k b).hom ≫ U.path _ _ _ (e.map q).src_eq (e.map q).tgt_eq := by
    rintro _ q rfl
    exact ⟨fun b => h (q.app _ b), fun b => (Category.id_comp _).symm, fun e => hh (e.map q)⟩
  obtain ⟨ks, ks₁, ks₂⟩ := nat (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).symm
  obtain ⟨kt, kt₁, kt₂⟩ := nat (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).symm
  obtain ⟨α, hα, hα'⟩ := (hφ 1).exists_natural_extension (F := fun a => F (s.app _ a))
    (G := fun a => F (t.app _ a)) (f := fun e => f (e.map s)) (g := fun e => f (e.map t))
    (fun τ => hf (τ.map s)) (fun τ => hf (τ.map t))
    (fun b => (ks b).hom ≫ U.arrow _ _ b rfl rfl ≫ (kt b).inv) fun {b b'} e => by
      exact square_conj (ks₂ e) (kt₂ e) (U.arrow_edge e rfl rfl rfl rfl rfl rfl (e.map _).src_eq
        (e.map _).tgt_eq (e.map _).src_eq (e.map _).tgt_eq)
  let A : ∀ (x y : (T _⦋0⦌) _⦋0⦌) (a : (T _⦋1⦌) _⦋0⦌), edgeSource T a = x → edgeTarget T a = y →
      (F x ⟶ F y) := fun x y a hx hy => eqToHom (congrArg F hx.symm) ≫ α a ≫ eqToHom (congrArg F hy)
  have hA : ∀ {a a'} (E : (T _⦋1⦌).Edge a a') {x y x' y'} hx hy hx' hy' (p : (T _⦋0⦌).Edge x x')
      (q : (T _⦋0⦌).Edge y y'), s.app _ E.edge = p.edge → t.app _ E.edge = q.edge →
      A x y a hx hy ≫ (f q).hom = (f p).hom ≫ A x' y' a' hx' hy' := by
    rintro a a' E x y x' y' rfl rfl rfl rfl p q hp hq
    obtain rfl : E.map s = p := SSet.Edge.ext hp
    obtain rfl : E.map t = q := SSet.Edge.ext hq
    simpa [A] using (hα' E).symm
  have hU : ∀ {x y b} hx hy {a} (ha : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) b = a) hx' hy',
      A _ _ a hx' hy' ≫ (h y).hom = (h x).hom ≫ U.arrow x y b hx hy := by
    rintro x y b rfl rfl _ rfl hx' hy'
    exact conj_eqToHom _ _ (ks₁ b) (kt₁ b) (hα b)
  refine ⟨{ obj := F
            path := fun x y p h₀ h₁ => (f (SSet.Edge.mk p h₀ h₁)).hom
            isIso_path := fun _ _ _ _ _ => inferInstance
            arrow := A
            path_triangle := fun _ _ _ t _ _ _ _ _ _ => hf (.mk t rfl rfl rfl)
            arrow_path := fun x y x' y' E hx hy hx' hy' hs hs' ht ht' =>
              hA (SSet.Edge.mk' E) hx hy hx' hy' (SSet.Edge.mk _ hs hs') (SSet.Edge.mk _ ht ht')
                ?_ ?_
            arrow_degenerate := fun x hx hx' => ?_
            arrow_comp := fun x y z τ hx hy hy' hz hx' hz' => ?_ }, h, ?_, ?_⟩
  · exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (T.map θ.op).app (op ⦋1⦌) E)
      SimplexCategory.δ_one_eq_const.symm
  · exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (T.map θ.op).app (op ⦋1⦌) E)
      SimplexCategory.δ_zero_eq_const.symm
  · obtain ⟨x₀, ⟨e⟩⟩ := (hφ 0).exists_edge x
    have k := hA (e.map (T.σ 0)) (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..) hx hx' e e
      (congrArg (fun r : T _⦋0⦌ ⟶ T _⦋0⦌ => r.app _ e.edge) (σ_comp_map_const T 0))
      (congrArg (fun r : T _⦋0⦌ ⟶ T _⦋0⦌ => r.app _ e.edge) (σ_comp_map_const T 1))
    have k' := hU (mapSpace.edgeSource_σ S x₀) (mapSpace.edgeTarget_σ S x₀)
      (congrArg (fun r : S _⦋0⦌ ⟶ T _⦋1⦌ => r.app _ x₀) (φ.naturality (SimplexCategory.σ 0).op))
      (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..)
    rw [U.arrow_degenerate, Category.comp_id] at k'
    replace k' := (cancel_mono (h x₀).hom).1 (k'.trans (Category.id_comp _).symm)
    exact (cancel_epi (f e).hom).1 (k.symm.trans ((congrArg (· ≫ (f e).hom) k').trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  · obtain ⟨τ₀, ⟨e⟩⟩ := (hφ 2).exists_edge τ
    have hv : ∀ (j : Fin 3) (i : Fin 2), T.δ j ≫ T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        T.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (j.succAbove i)).op := fun j i => by
      rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
      rfl
    have path : ∀ (i : Fin 3) {x₁ : (T _⦋0⦌) _⦋0⦌}, triangleVertex T τ i = x₁ →
        ∃ p : (T _⦋0⦌).Edge ((φ.app (op ⦋0⦌)).app _ (triangleVertex S τ₀ i)) x₁,
          p.edge = (T.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app _ e.edge := by
      rintro i _ rfl
      exact ⟨.mk _ ((e.map _).src_eq.trans (congrArg (fun r : S _⦋2⦌ ⟶ T _⦋0⦌ => r.app _ τ₀)
        (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op)).symm) (e.map _).tgt_eq, rfl⟩
    obtain ⟨p, hp⟩ := path 0 ((edgeSource_δ T τ 2).symm.trans hx)
    obtain ⟨q, hq⟩ := path 1 ((edgeSource_δ T τ 0).symm.trans hy')
    obtain ⟨r, hr⟩ := path 2 ((edgeTarget_δ T τ 0).symm.trans hz)
    have key : ∀ (j : Fin 3) {x₁ y₁ : (T _⦋0⦌) _⦋0⦌} hx₁ hy₁
        (p₁ : (T _⦋0⦌).Edge ((φ.app (op ⦋0⦌)).app _ (triangleVertex S τ₀ (j.succAbove 0))) x₁)
        (q₁ : (T _⦋0⦌).Edge ((φ.app (op ⦋0⦌)).app _ (triangleVertex S τ₀ (j.succAbove 1))) y₁),
        p₁.edge = (T.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (j.succAbove 0)).op).app _ e.edge →
        q₁.edge = (T.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (j.succAbove 1)).op).app _ e.edge →
        ((h _).inv ≫ (f p₁).hom) ≫ A x₁ y₁ ((T.δ j).app _ τ) hx₁ hy₁ =
          U.arrow _ _ ((S.δ j).app _ τ₀) (edgeSource_δ S τ₀ j) (edgeTarget_δ S τ₀ j) ≫
            (h _).inv ≫ (f q₁).hom := by
      intro j x₁ y₁ hx₁ hy₁ p₁ q₁ hp₁ hq₁
      have n : ∀ i : Fin 3, triangleVertex T ((φ.app (op ⦋2⦌)).app _ τ₀) i =
          (φ.app (op ⦋0⦌)).app _ (triangleVertex S τ₀ i) := fun i =>
        (congrArg (fun r : S _⦋2⦌ ⟶ T _⦋0⦌ => r.app _ τ₀)
          (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op)).symm
      have k := hA (e.map (T.δ j)) ((edgeSource_δ T _ j).trans (n _))
        ((edgeTarget_δ T _ j).trans (n _)) hx₁ hy₁ p₁ q₁
        ((congrArg (fun r : T _⦋2⦌ ⟶ T _⦋0⦌ => r.app _ e.edge) (hv j 0)).trans hp₁.symm)
        ((congrArg (fun r : T _⦋2⦌ ⟶ T _⦋0⦌ => r.app _ e.edge) (hv j 1)).trans hq₁.symm)
      have k' := hU (edgeSource_δ S τ₀ j) (edgeTarget_δ S τ₀ j)
        (congrArg (fun r : S _⦋2⦌ ⟶ T _⦋1⦌ => r.app _ τ₀) (φ.naturality (SimplexCategory.δ j).op))
        ((edgeSource_δ T _ j).trans (n _)) ((edgeTarget_δ T _ j).trans (n _))
      rw [Category.assoc, ← k, Iso.inv_comp_eq, ← reassoc_of% k', Iso.hom_inv_id_assoc]
      rfl
    exact comp_of_squares (key 2 hx hy p q hp hq) (key 0 hy' hz q r hq hr) (key 1 hx' hz' p r hp hr)
      (U.arrow_comp ..)
  · intro x y p h₀ h₁ h₀' h₁'
    exact hh (SSet.Edge.mk p h₀ h₁)
  · exact fun x y a hx hy hx' hy' => hU hx hy rfl hx' hy'

end EdgeValues

end HigherCat
