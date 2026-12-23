import Canon.Lemmas.InfinityCat.JoinFamiliesModulesIso
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# CoCartesian edges of modules in a join-semilattice

An edge of modules over commutative algebras in a join-semilattice is coCartesian over algebras
and pointed finite sets exactly when its target is the least possible: each member is the join of
the target algebra and the members sent to it.  Pushing a module forward along `x ≤ x'` joins it
with `x'`.

## Main results

* `InfinityCat.ModFam.algebraOf`, `InfinityCat.ModFam.eq_algebraOf`: the algebras are the elements.
* `InfinityCat.ModFam.isCoCartesianEdge_proj`, `InfinityCat.ModFam.le_of_isCoCartesianEdge_proj`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

/-- A coCartesian edge of `Mod(C)^⊗` that lies over one algebra is coCartesian in the fibre. -/
theorem isCoCartesianEdge_commutativeModulesOver {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    {e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (commutativeModules.proj q) e.1) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) e := by
  intro n σ₀ τ h hσ₀
  obtain ⟨σ, h₁, h₂⟩ := he n (σ₀ ≫ (commutativeModulesOver q A).ι) (lift (const A) τ) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [commutativeModules.proj, Category.assoc, lift_fst]
        rw [fibre_ι_comp, comp_const, comp_const]
      · simp only [commutativeModules.proj, Category.assoc, lift_snd]
        exact h)
    (congrArg Subtype.val hσ₀)
  have hA : σ ≫ commutativeModules.toAlgebras q = const A := by
    have := congrArg (· ≫ fst _ _) h₂
    simpa only [commutativeModules.proj, Category.assoc, lift_fst] using this
  refine ⟨Subcomplex.lift σ (range_le_fibre _ _ _ hA), ?_, ?_⟩
  · rw [← cancel_mono (commutativeModulesOver q A).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [commutativeModulesOver.proj, Subcomplex.lift_ι_assoc]
    have := congrArg (· ≫ snd _ _) h₂
    simpa only [commutativeModules.proj, Category.assoc, lift_snd] using this

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The commutative algebra of an element. -/
noncomputable def algebraOf (x : L) :
    (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ :=
  (toAlgebras L).app _ (nerveEquiv.symm ⟨x, ⟨0, fun a => a.elim0⟩, fun a => a.elim0⟩)

/-- The element of the algebra of an element. -/
theorem algebraValue_algebraOf (x : L) : algebraValue (algebraOf x) = x := by
  rw [algebraValue, algebraSection, show (homVertexEquiv NFin.{u} (nerve (JoinFam L))).symm
    (algebraOf x).1 = _ from homVertexEquiv_symm_algebraFamilies _]
  exact dif_pos Nat.one_pos

/-- The element of the algebra of a pair. -/
theorem algebraValue_toAlgebras (w : (nerve (ModFam L)) _⦋0⦌) :
    algebraValue ((toAlgebras L).app _ w) = vertexBase w := by
  rw [algebraValue, algebraSection, show (homVertexEquiv NFin.{u} (nerve (JoinFam L))).symm
    ((toAlgebras L).app _ w).1 = _ from homVertexEquiv_symm_algebraFamilies _]
  exact dif_pos Nat.one_pos

/-- Algebras with the same element are equal. -/
theorem algebraValue_injective : Function.Injective (algebraValue (L := L)) := fun a b h =>
  Subtype.ext ((homVertexEquiv NFin.{u} (nerve (JoinFam L))).symm.injective
    ((algebraSection_eq a).trans ((congrArg (fun x => nerveMap (JoinFam.constSection x)) h).trans
      (algebraSection_eq b).symm)))

/-- Every algebra is the algebra of its element. -/
theorem eq_algebraOf (a : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    a = algebraOf (algebraValue a) :=
  algebraValue_injective (algebraValue_algebraOf _).symm

/-- Two maps to algebras with the same elements at vertices are equal. -/
theorem hom_ext_algebras {T : SSet.{u}}
    {G H : T ⟶ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u})}
    (h : ∀ t : T _⦋0⦌, algebraValue (G.app _ t) = algebraValue (H.app _ t)) : G = H :=
  vertexSeparated inf_le_left G H fun t => algebraValue_injective (h t)

/-- Along an edge of algebras the elements increase. -/
theorem algebraValue_mono {n : SimplexCategory}
    (a : stdSimplex.{u}.obj n ⟶ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}))
    {i j : Fin (n.len + 1)} (hij : i ≤ j) :
    algebraValue (a.app _ (stdSimplex.obj₀Equiv.symm i)) ≤
      algebraValue (a.app _ (stdSimplex.obj₀Equiv.symm j)) := by
  let e : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe i j hij
  have hE : ∀ (k : Fin 2) (l : Fin (n.len + 1)), e.toOrderHom k = l →
      (stdSimplex.map e ≫ a).app _ (SSet.InitialVertex.V k) =
        a.app _ (stdSimplex.obj₀Equiv.symm l) := by
    intro k l hl
    refine congrArg (a.app _) (stdSimplex.objEquiv.injective ?_)
    ext z
    exact congrArg Fin.val hl
  have hcard : 0 < (vertexFam ((algebraSection (JoinFam.proj L)
      ((stdSimplex.map e ≫ a).app _ (SSet.InitialVertex.V 0))).app _ (NFin.pt 1))).card := by
    rw [algebraSection_eq]
    exact Nat.one_pos
  have h := le_of_edge (inf_le_left : operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) ≤ _)
    (stdSimplex.map e ≫ a) (NFin.pt 1) 0 ⊥ hcard
  exact le_of_eq_of_le (congrArg algebraValue (hE 0 i rfl)).symm
    (le_of_le_of_eq h (congrArg algebraValue (hE 1 j rfl)))

/-- A pair as a module lies over the algebra of its element. -/
@[reassoc]
theorem toModules_toAlgebras :
    toModules L ≫ commutativeModules.toAlgebras (JoinFam.proj L) = toAlgebras L := by
  ext n s
  exact congrArg ((toAlgebras L).app n) (Equiv.apply_symm_apply SSet.yonedaEquiv s)

/-- A pair as a module lies over the set of indices of its family. -/
@[reassoc]
theorem toModules_toFinPointed :
    toModules L ≫ commutativeModules.toFinPointed (JoinFam.proj L) = nerveMap (index L) := by
  ext n s
  exact congrArg ((nerveMap (index L)).app n) (Equiv.apply_symm_apply SSet.yonedaEquiv s)

/-- A vertex of the standard simplex goes to the vertex of the image simplex. -/
theorem app_obj₀ {X : SSet.{u}} {n : ℕ} (φ : Δ[n] ⟶ X) (i : Fin (n + 1)) :
    φ.app _ (stdSimplex.obj₀Equiv.symm i) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (yonedaEquiv φ) :=
  (congrArg (φ.app _) (stdSimplex.obj₀Equiv.injective rfl : stdSimplex.obj₀Equiv.symm i =
    (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
      (stdSimplex.objEquiv.symm (𝟙 _)))).trans
    (NatTrans.naturality_apply φ _ _)

omit [OrderBot L] in
/-- A simplex of pairs with given pointed maps, members and elements. -/
def pairSimplex {m : ℕ} (α : ComposableArrows FinPtd.{u} m) (b : Fin (m + 1) → L)
    (hb : Monotone b) (y : ∀ i, Fin (α.obj i).card → L) (hby : ∀ i a, b i ≤ y i a)
    (hy : ∀ (i j : Fin (m + 1)) (f : i ⟶ j) a a', α.map f a = some a' → y i a ≤ y j a') :
    ComposableArrows (ModFam L) m where
  obj i := ⟨b i, ⟨(α.obj i).card, y i⟩, hby i⟩
  map {i j} f := ⟨⟨α.map f, hy i j f⟩, hb (leOfHom f)⟩
  map_id i := Subtype.ext (Subtype.ext (α.map_id i))
  map_comp f g := Subtype.ext (Subtype.ext (α.map_comp f g))

/-- The members of the least possible target of an edge are below every bound of the element and
the members sent to them. -/
theorem memOr_le_of_least (t : ComposableArrows (ModFam L) 1) (φ : (0 : Fin 2) ⟶ 1)
    (ht : ∀ b, (t.obj 1).fam.mem b ≤
      (t.obj 1).base ⊔ JoinFam.push (t.map φ).1.1 (t.obj 0).fam.mem b)
    (z : ComposableArrows FinPtd.{u} 1) (hz : t ⋙ index L = z) (c : Fin (z.obj 1).card) {l : L}
    (hb : (t.obj 1).base ≤ l)
    (h : ∀ a, z.map φ a = some c → memOr (t.obj 0).fam ⊥ a ≤ l) :
    memOr (t.obj 1).fam ⊥ c ≤ l := by
  subst hz
  have e : memOr (t.obj 1).fam ⊥ c = (t.obj 1).fam.mem c := dif_pos c.2
  refine le_of_eq_of_le e ((ht c).trans (sup_le hb (JoinFam.push_le _ _ fun a ha => ?_)))
  have e' : memOr (t.obj 0).fam ⊥ a = (t.obj 0).fam.mem a := dif_pos a.2
  exact le_of_eq_of_le e'.symm (h a ha)

/-- An edge of pairs into the least possible target is coCartesian over algebras and pointed
finite sets. -/
theorem isCoCartesianEdge_proj {M N : ModFam L} (g : M ⟶ N)
    (hg : ∀ b, N.fam.mem b ≤ N.base ⊔ JoinFam.push g.1.1 M.fam.mem b) :
    IsCoCartesianEdge (commutativeModules.proj (JoinFam.proj L))
      ((toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) := by
  intro n σ₀ τ h hσ₀
  let E : (Λ[n + 2, 0] : SSet.{u}) ⟶ nerve (ModFam L) := σ₀ ≫ (modulesIso L).inv
  have hE : E ≫ toModules L = σ₀ := by
    change σ₀ ≫ (modulesIso L).inv ≫ (modulesIso L).hom = σ₀
    rw [Iso.inv_hom_id, Category.comp_id]
  have hproj : ∀ {Y : SSet.{u}}
      (π : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) ⊗ NFin.{u} ⟶ Y)
      (ψ : nerve (ModFam L) ⟶ Y), toModules L ≫ commutativeModules.proj _ ≫ π = ψ →
      E ≫ ψ = Λ[n + 2, 0].ι ≫ τ ≫ π := by
    rintro Y π ψ rfl
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _ ≫ π) hE)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) h).trans (Category.assoc _ _ _)))
  have hEα : E ≫ nerveMap (index L) = Λ[n + 2, 0].ι ≫ τ ≫ snd _ _ :=
    hproj _ _ ((congrArg (toModules L ≫ ·) (lift_snd _ _)).trans toModules_toFinPointed)
  have hEa : E ≫ toAlgebras L = Λ[n + 2, 0].ι ≫ τ ≫ fst _ _ :=
    hproj _ _ ((congrArg (toModules L ≫ ·) (lift_fst _ _)).trans toModules_toAlgebras)
  let α : ComposableArrows FinPtd.{u} (n + 2) := yonedaEquiv (τ ≫ snd _ _)
  let a := τ ≫ fst _ _
  let v : Fin (n + 3) → (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ := fun i =>
    ⟨stdSimplex.obj₀Equiv.symm i, by rw [SSet.horn_obj_zero]; trivial⟩
  let W : Fin (n + 3) → ModFam L := fun i =>
    (E.app _ (v i) : ComposableArrows (ModFam L) 0).left
  have hW : ∀ i, (index L).obj (W i) = α.obj i := fun i =>
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left)
      ((congrArg (fun φ => φ.app _ (v i)) hEα).trans (app_obj₀ (τ ≫ snd _ _) i))
  have hWb : ∀ i, (W i).base = algebraValue (a.app _ (stdSimplex.obj₀Equiv.symm i)) := fun i =>
    (algebraValue_toAlgebras _).symm.trans
      (congrArg algebraValue (congrArg (fun φ => φ.app _ (v i)) hEa))
  let y : ∀ i, Fin (α.obj i).card → L := fun i c => memOr (W i).fam ⊥ c
  have hby : ∀ i c, algebraValue (a.app _ (stdSimplex.obj₀Equiv.symm i)) ≤ y i c := fun i c => by
    rw [← hWb]
    have hc : (c : ℕ) < (W i).fam.card := lt_of_lt_of_eq c.2 (congrArg FinPtd.card (hW i)).symm
    have e : memOr (W i).fam ⊥ c = (W i).fam.mem ⟨c, hc⟩ := dif_pos hc
    exact le_of_le_of_eq ((W i).base_le ⟨c, hc⟩) e.symm
  have hedge : ∀ {i j : Fin (n + 3)} (hij : i ≤ j) (θ : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌),
      θ.1 = stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j hij) →
      ∀ t : ComposableArrows (ModFam L) 1, t = E.app _ θ →
        t.obj 0 = W i ∧ t.obj 1 = W j ∧
          t ⋙ index L = (nerve FinPtd.{u}).map (SimplexCategory.mkOfLe i j hij).op α := by
    intro i j hij θ hθ t ht
    have hv : ∀ k : Fin 2, (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op θ =
        v ((SimplexCategory.mkOfLe i j hij).toOrderHom k) := fun k => by
      refine Subtype.ext ?_
      change (Δ[n + 2] : SSet.{u}).map _ θ.1 = _
      rw [hθ]
      exact stdSimplex.obj₀Equiv.injective rfl
    have ho : ∀ k : Fin 2, t.obj k = W ((SimplexCategory.mkOfLe i j hij).toOrderHom k) := fun k => by
      subst ht
      exact (congrArg (fun z : ComposableArrows (ModFam L) 0 => z.left)
        ((congrArg (E.app _) (hv k)).symm.trans (NatTrans.naturality_apply E _ θ))).symm
    refine ⟨ho 0, ho 1, ?_⟩
    subst ht
    refine (congrArg (fun φ => φ.app _ θ) hEα).trans ?_
    refine (congrArg ((τ ≫ snd _ _).app _) (hθ.trans ?_)).trans
      (NatTrans.naturality_apply (τ ≫ snd _ _) (SimplexCategory.mkOfLe i j hij).op
        (stdSimplex.objEquiv.symm (𝟙 _)))
    exact stdSimplex.objEquiv.injective (Category.comp_id _).symm
  let φ₁ : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hmem : ∀ (i j : Fin (n + 3)) (hij : i ≤ j),
      stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j hij) ∈
        (SSet.horn.{u} (n + 2) 0).obj (op ⦋1⦌) →
      ∀ c c', α.map (homOfLE hij) c = some c' → y i c ≤ y j c' := by
    intro i j hij hmem c c' hc
    obtain ⟨h0, h1, hz⟩ := hedge hij ⟨_, hmem⟩ rfl _ rfl
    have := memOr_le_of_index ((E.app _ ⟨_, hmem⟩ : ComposableArrows (ModFam L) 1) ⋙ family L)
      _ hz ⊥ φ₁ c c' hc
    exact le_of_eq_of_le (congrArg (fun M : ModFam L => memOr M.fam ⊥ c) h0).symm
      (le_of_le_of_eq this (congrArg (fun M : ModFam L => memOr M.fam ⊥ c') h1))
  have hy : ∀ (i j : Fin (n + 3)) (f : i ⟶ j) c c',
      α.map f c = some c' → y i c ≤ y j c' := by
    intro i j f c c' hc
    by_cases hmem' : stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j (leOfHom f)) ∈
        (SSet.horn.{u} (n + 2) 0).obj (op ⦋1⦌)
    · exact hmem i j (leOfHom f) hmem' c c' hc
    have hall : ∀ k : Fin (n + 3), k = 0 ∨ k = i ∨ k = j := by
      intro k
      by_contra hk
      push Not at hk
      refine hmem' fun hU => ?_
      have hk' : k ∈ Set.range (stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.mkOfLe i j (leOfHom f))) ∪ {0} := hU.symm ▸ Set.mem_univ k
      rcases hk' with ⟨z, hz⟩ | hz
      · fin_cases z
        · exact hk.2.1 hz.symm
        · exact hk.2.2 hz.symm
      · exact hk.1 hz
    have hij : (i : ℕ) ≤ j := leOfHom f
    obtain ⟨hn, hi, hj⟩ : n = 0 ∧ (i : ℕ) = 1 ∧ (j : ℕ) = 2 := by
      rcases hall ⟨1, by omega⟩ with h1 | h1 | h1 <;>
        rcases hall ⟨2, by omega⟩ with h2 | h2 | h2 <;>
          simp only [Fin.ext_iff, Fin.val_zero] at h1 h2 <;> try omega
      refine ⟨?_, h1.symm, h2.symm⟩
      by_contra hn
      rcases hall ⟨3, by omega⟩ with h3 | h3 | h3 <;>
        simp only [Fin.ext_iff, Fin.val_zero] at h3 <;> omega
    subst hn
    obtain rfl : i = 1 := Fin.ext hi
    obtain rfl : j = 2 := Fin.ext hj
    let θ : (Λ[2, 0] : SSet.{u}) _⦋1⦌ := hornInitialEdge 0
    have hθ : θ.1 = stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) :=
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun k => by fin_cases k <;> rfl)))
    obtain ⟨h0, h1, hz⟩ := hedge (by decide) θ hθ _ rfl
    have hE0 : (E.app _ θ : ComposableArrows (ModFam L) 1) = ComposableArrows.mk₁ g := by
      change (modulesIso L).inv.app _ (σ₀.app _ (hornInitialEdge 0)) = _
      rw [hσ₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (modulesIso L).hom_inv_id _) _
    have hg' : ∀ b, ((E.app _ θ : ComposableArrows (ModFam L) 1).obj 1).fam.mem b ≤
        ((E.app _ θ : ComposableArrows (ModFam L) 1).obj 1).base ⊔
          JoinFam.push ((E.app _ θ : ComposableArrows (ModFam L) 1).map φ₁).1.1
            ((E.app _ θ : ComposableArrows (ModFam L) 1).obj 0).fam.mem b := by
      rw [hE0]
      exact hg
    refine le_of_eq_of_le (congrArg (fun M : ModFam L => memOr M.fam ⊥ c) h1).symm ?_
    refine memOr_le_of_least _ φ₁ hg' _ hz c ?_ fun a ha => ?_
    · exact le_of_eq_of_le ((congrArg ModFam.base h1).trans (hWb 1))
        ((algebraValue_mono _ (leOfHom f)).trans (hby 2 c'))
    · refine le_of_eq_of_le (congrArg (fun M : ModFam L => memOr M.fam ⊥ a) h0) ?_
      refine hmem 0 2 (by decide) ?_ a c' ?_
      · intro hU
        have h' : (1 : Fin 3) ∈ Set.range (stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))) ∪ {0} := hU.symm ▸ Set.mem_univ _
        rcases h' with ⟨z, hz'⟩ | hz'
        · fin_cases z
          · have h0 : (0 : Fin 3) = 1 := hz'
            exact absurd h0 (by decide)
          · have h0 : (2 : Fin 3) = 1 := hz'
            exact absurd h0 (by decide)
        · exact absurd hz' (by decide)
      · refine (congrFun (α.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) f) a).trans ?_
        exact (congrArg (fun o => Option.bind o (α.map f)) ha).trans hc
  let s : (nerve (ModFam L)).obj (op ⦋n + 2⦌) := pairSimplex α _
    (fun i j hij => algebraValue_mono a hij) y hby hy
  let S : Δ[n + 2] ⟶ nerve (ModFam L) := yonedaEquiv.symm s
  have hSα : S ≫ nerveMap (index L) = τ ≫ snd _ _ := by
    refine SSet.yonedaEquiv.injective ?_
    exact (congrArg ((nerveMap (index L)).app _)
      (Equiv.apply_symm_apply SSet.yonedaEquiv s)).trans rfl
  have hSv : ∀ i, (S.app _ (stdSimplex.obj₀Equiv.symm i) : ComposableArrows (ModFam L) 0).left =
      (s : ComposableArrows (ModFam L) (n + 2)).obj i := fun i => by
    rw [app_obj₀, Equiv.apply_symm_apply]
    rfl
  have hSa : S ≫ toAlgebras L = a := hom_ext_algebras fun t => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    exact (algebraValue_toAlgebras _).trans (congrArg ModFam.base (hSv i))
  refine ⟨S ≫ toModules L, ?_, ?_⟩
  · rw [← hE, ← Category.assoc]
    refine congrArg (· ≫ toModules L) (ChainFactorization.NerveOver.hom_ext (index L) ?_ fun t => ?_)
    · exact ((Category.assoc _ _ _).trans (congrArg (Λ[n + 2, 0].ι ≫ ·) hSα)).trans hEα.symm
    · obtain ⟨t, ht⟩ := t
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      refine ComposableArrows.ext₀ ((hSv i).trans ?_)
      have ext' : ∀ {P Q : ModFam L}, P.base = Q.base → P.fam = Q.fam → P = Q := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
        rfl
      exact ext' (hWb i).symm (ext_memOr rfl (congrArg FinPtd.card (hW i)) ⊥ fun c =>
        (dif_pos c.2))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, commutativeModules.proj, lift_fst]
      exact (congrArg (S ≫ ·) toModules_toAlgebras).trans hSa
    · rw [Category.assoc, Category.assoc, commutativeModules.proj, lift_snd]
      exact (congrArg (S ≫ ·) toModules_toFinPointed).trans hSα

/-- The target of a coCartesian edge of pairs over algebras and pointed finite sets is the least
possible. -/
theorem le_of_isCoCartesianEdge_proj {M N : ModFam L} (g : M ⟶ N)
    (he : IsCoCartesianEdge (commutativeModules.proj (JoinFam.proj L))
      ((toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) (b : Fin N.fam.card) :
    N.fam.mem b ≤ N.base ⊔ JoinFam.push g.1.1 M.fam.mem b := by
  let N' : ModFam L := ⟨N.base, ⟨N.fam.card, fun b => N.base ⊔ JoinFam.push g.1.1 M.fam.mem b⟩,
    fun _ => le_sup_left⟩
  let g' : M ⟶ N' := ⟨⟨g.1.1, fun a b h => le_sup_of_le_right (JoinFam.le_push _ _ h)⟩, g.2⟩
  let X := commutativeModules (JoinFam.proj L)
  let e := (toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have hs : X.δ 1 ((toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g')) = X.δ 1 e := by
    have hk : (nerve (ModFam L)).δ (1 : Fin 2) (ComposableArrows.mk₁ g') =
        (nerve (ModFam L)).δ (1 : Fin 2) (ComposableArrows.mk₁ g) := ComposableArrows.ext₀ rfl
    exact (δ_naturality_apply (toModules L) 1 _).symm.trans ((congrArg ((toModules L).app _)
      hk).trans (δ_naturality_apply (toModules L) 1 _))
  let P := toModules L ≫ commutativeModules.proj (JoinFam.proj L)
  have hP : P.app (op ⦋1⦌) (ComposableArrows.mk₁ g') = P.app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
    have hα : (nerveMap (index L)).app (op ⦋1⦌) (ComposableArrows.mk₁ g') =
        (nerveMap (index L)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
      (nerveMap_app_mk₁ (index L) g').trans (nerveMap_app_mk₁ (index L) g).symm
    have ha : (toAlgebras L).app (op ⦋1⦌) (ComposableArrows.mk₁ g') =
        (toAlgebras L).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
      refine SSet.yonedaEquiv.symm.injective (hom_ext_algebras fun t => ?_)
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [app_obj₀, app_obj₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ((congrArg algebraValue (NatTrans.naturality_apply (toAlgebras L) _ _).symm).trans
        (algebraValue_toAlgebras _)).trans (Eq.trans ?_
          ((congrArg algebraValue (NatTrans.naturality_apply (toAlgebras L) _ _).symm).trans
            (algebraValue_toAlgebras _)).symm)
      fin_cases i <;> rfl
    refine Prod.ext ?_ ?_
    · exact ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g')) toModules_toAlgebras).trans
        (ha.trans (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) toModules_toAlgebras).symm))
    · exact ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g')) toModules_toFinPointed).trans
        (hα.trans (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) toModules_toFinPointed).symm))
  let τ := ((operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) ⊗ NFin.{u}).σ 1
    ((commutativeModules.proj (JoinFam.proj L)).app _ e)
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex ((toModules L).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g')) hs τ (δ_comp_σ_succ_apply (i := 1) _)
    ((δ_comp_σ_self_apply (i := 1) _).trans hP.symm)
  let t' : (nerve (ModFam L)) _⦋2⦌ := (modulesIso L).inv.app _ σ
  let t : ComposableArrows (ModFam L) 2 := t'
  have hinv : ∀ {k : SimplexCategoryᵒᵖ} (x : (nerve (ModFam L)).obj k),
      (modulesIso L).inv.app k ((toModules L).app k x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (modulesIso L).hom_inv_id _) x
  have ht₂ : (nerve (ModFam L)).δ 2 t' = ComposableArrows.mk₁ g := by
    exact (δ_naturality_apply (modulesIso L).inv 2 σ).symm.trans
      ((congrArg ((modulesIso L).inv.app _) h₂).trans (hinv _))
  have ht₁ : (nerve (ModFam L)).δ 1 t' = ComposableArrows.mk₁ g' := by
    exact (δ_naturality_apply (modulesIso L).inv 1 σ).symm.trans
      ((congrArg ((modulesIso L).inv.app _) h₁).trans (hinv _))
  have hσ'' : ((modulesIso L).inv ≫ (modulesIso L).hom).app (op ⦋2⦌) σ = σ := by
    rw [(modulesIso L).inv_hom_id]
    rfl
  have hσ' : σ = (toModules L).app (op ⦋2⦌) t' := hσ''.symm
  have hz : t ⋙ index L = (nerve FinPtd.{u}).σ 1
      ((nerveMap (index L)).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) := by
    refine (congrArg (fun φ => φ.app (op ⦋2⦌) t') toModules_toFinPointed).symm.trans ?_
    refine (congrArg ((commutativeModules.toFinPointed _).app _) hσ').symm.trans ?_
    refine (congrArg Prod.snd hσ).trans ?_
    exact congrArg ((nerve FinPtd.{u}).σ 1)
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) toModules_toFinPointed)
  have ho₁ : t.obj 1 = N := congrArg (fun z : ComposableArrows (ModFam L) 1 => z.obj 1) ht₂
  have ho₂ : t.obj 2 = N' := congrArg (fun z : ComposableArrows (ModFam L) 1 => z.obj 1) ht₁
  have hid : ∀ (u : ComposableArrows FinPtd.{u} 1) (a : Fin (u.obj 1).card),
      ((nerve FinPtd.{u}).σ 1 u : ComposableArrows FinPtd.{u} 2).map
        (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) a = some a := fun u a =>
    congrFun (u.map_id 1) a
  have key := memOr_le_of_index (t ⋙ family L) _ hz ⊥ (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
    b b (hid ((nerveMap (index L)).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) b)
  have e : ∀ (P : JoinFam L) (a : Fin P.card), memOr P ⊥ a = P.mem a := fun P a => dif_pos a.2
  exact le_of_eq_of_le ((congrArg (fun M : ModFam L => memOr M.fam ⊥ b) ho₁).trans (e _ b)).symm
    (le_of_le_of_eq key ((congrArg (fun M : ModFam L => memOr M.fam ⊥ b) ho₂).trans (e N'.fam b)))

end ModFam

end InfinityCat
