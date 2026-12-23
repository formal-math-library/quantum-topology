import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.ColimitFamily
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Proofs.ColimitFamilyPreserves
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Coproducts as filtered colimits of their finite stages

In a quasicategory with small colimits and an object `z` which is zero in the homotopy category, a
small coproduct is the colimit, over the finite sets of indices, of the coproducts of the diagrams
which keep the summands in the finite set and replace the others by `z`.  So a map from a compact
object to a small coproduct is determined by what the maps out of the coproduct do on finitely
many summands.

## Main results

* `InfinityCat.DiscreteDiagram.exists_isColimitCocone_finitelySupported`: the coproduct and the
  factorisation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Natural transformations between functors to a preorder give the same homotopy of nerves. -/
theorem nerveHomotopy_eq_of_preorder {A B : Type u} [Preorder A] [Preorder B] {F F' G G' : A ⥤ B}
    (α : F ⟶ G) (β : F' ⟶ G') (h : ∀ a, F.obj a = F'.obj a) (h' : ∀ a, G.obj a = G'.obj a) :
    nerveHomotopy α = nerveHomotopy β := by
  obtain rfl : F = F' := CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _
  obtain rfl : G = G' := CategoryTheory.Functor.ext h' fun _ _ _ => Subsingleton.elim _ _
  rw [show α = β from NatTrans.ext (funext fun _ => Subsingleton.elim _ _)]

namespace DiscreteDiagram

variable {S : Type u} {C : SSet.{u}}

/-- A family of maps as one map out of the product with a discrete simplicial set. -/
def familyMap {T : SSet.{u}} (g : S → (T ⟶ C)) : sset S ⊗ T ⟶ C where
  app m := ↾fun q => (g q.1).app m q.2
  naturality _ _ θ := by
    ext q
    exact NatTrans.naturality_apply (g q.1) θ q.2

/-- A family of maps restricted to one index. -/
theorem lift_const_familyMap {T : SSet.{u}} (g : S → (T ⟶ C)) (s : (sset S) _⦋0⦌) :
    lift (SSet.const s) (𝟙 T) ≫ familyMap g = g s := by
  ext m t
  rfl

open scoped Classical in
/-- The position of a finite stage, or of the whole, relative to one index. -/
noncomputable def position (k : S) : WithTop (Finset S) →o ULift.{u} (Fin 2) where
  toFun q := WithTop.recTopCoe ⟨1⟩ (fun s => if k ∈ s then ⟨1⟩ else ⟨0⟩) q
  monotone' q q' h := by
    cases q' with
    | top => exact ULift.up_le.2 (Fin.le_last _)
    | coe s' =>
      cases q with
      | top => exact absurd h (by simp)
      | coe s =>
        have hs : s ⊆ s' := WithTop.coe_le_coe.1 h
        by_cases hk : k ∈ s
        · simp [hk, hs hk]
        · simp only [WithTop.recTopCoe_coe, if_neg hk]
          exact ULift.up_le.2 (Fin.zero_le _)

/-- A coproduct in a cocomplete quasicategory with a zero object in its homotopy category, so
chosen that maps into it from compact objects are determined on finitely many summands. -/
theorem exists_isColimitCocone_finitelySupported [SSet.Quasicategory C] [Small.{w} S]
    (hC : SSet.IsCocomplete.{w} C) {z : C _⦋0⦌}
    (hz : IsZero (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) z))
    (p : sset S ⟶ C) :
    ∃ (h : sset S ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌) (hh : IsColimitCocone h y), ι₀ ≫ h = p ∧
      ∀ (x : C _⦋0⦌), SSet.IsCardinalCompact Cardinal.aleph0.{w} x → ∀ f : Edge x y,
        ∃ (s : Finset S) (v : ((truncation 2).obj C).HomotopyCategory)
          (g : Truncated.HomotopyCategory.mk x ⟶ v) (l : v ⟶ Truncated.HomotopyCategory.mk y),
          g ≫ l = Truncated.HomotopyCategory.homMk f.toTruncated ∧
          ∀ (Z : ((truncation 2).obj C).HomotopyCategory)
            (m m' : Truncated.HomotopyCategory.mk y ⟶ Z),
            (∀ k ∈ s, Truncated.HomotopyCategory.homMk (leg hh k).toTruncated ≫ m =
              Truncated.HomotopyCategory.homMk (leg hh k).toTruncated ≫ m') → l ≫ m = l ≫ m' := by
  classical
  -- the stages
  let e : ∀ k : S, Edge z (p.app _ k) := fun k =>
    (TwoCells.exists_homMk_eq (hz.to_ (Truncated.HomotopyCategory.mk (p.app _ k)))).choose
  let D : S → (nerve (ULift.{u} (Fin 2)) ⟶ C) := fun k =>
    (stdSimplex.isoNerve 1).inv ≫ SSet.yonedaEquiv.symm (e k).edge
  have hD₀ : ∀ k, (D k).app (op ⦋0⦌) (nerveEquiv.symm (⟨0⟩ : ULift.{u} (Fin 2))) = z := fun k => by
    refine Eq.trans ?_ (e k).src_eq
    exact congrArg (C.map · (e k).edge) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext_zero_left _ _ rfl))
  have hD₁ : ∀ k, (D k).app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : ULift.{u} (Fin 2))) = p.app _ k := fun k => by
    refine Eq.trans ?_ (e k).tgt_eq
    exact congrArg (C.map · (e k).edge) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext_zero_left _ _ rfl))
  let Q := WithTop (Finset S)
  let H : sset S ⊗ nerve Q ⟶ C := familyMap fun k => nerveMap (position k).monotone.functor ≫ D k
  obtain ⟨G, a, hG₀, hG₁, hG⟩ := exists_colimitFamily (K := sset S) H fun q => by
    have : Small.{w} S := inferInstance
    obtain ⟨c, hc⟩ := hC (sset S) (fun _ => inferInstanceAs (Small.{w} S))
      (lift (𝟙 _) (SSet.const q) ≫ H)
    exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩
  let top : (nerve Q) _⦋0⦌ := nerveEquiv.symm ⊤
  let h : sset S ⊗ Δ[1] ⟶ C := lift (𝟙 _) (SSet.const top) ▷ Δ[1] ≫ G
  have hh : IsColimitCocone h (a.app _ top) := hG top
  have hp : ι₀ ≫ h = p := by
    refine hom_ext fun k => ?_
    rw [show ι₀ ≫ h = lift (𝟙 _) (SSet.const top) ≫ H by rw [ι₀_comp_assoc, hG₀]]
    refine Eq.trans ?_ (hD₁ k)
    exact congrArg ((D k).app _) (ComposableArrows.ext₀ rfl)
  refine ⟨h, a.app _ top, hh, hp, fun x hx f => ?_⟩
  -- the finite stages have the whole as colimit
  let incl : Finset S ⥤ Q := Monotone.functor (f := fun s : Finset S => (s : Q))
    fun _ _ hs => WithTop.coe_le_coe.2 hs
  let α : incl ⟶ (Functor.const (Finset S)).obj (⊤ : Q) :=
    { app := fun s => homOfLE le_top }
  let hQ : nerve (Finset S) ⊗ Δ[1] ⟶ nerve Q := nerveHomotopy α
  have hQ₁ : ι₁ ≫ hQ = SSet.const top := by
    rw [ι₁_nerveHomotopy, nerveMap_const]
  have hk : ∀ k : (sset S) _⦋0⦌, IsColimitCocone (hQ ≫ lift (SSet.const k) (𝟙 _) ≫ ι₀ ≫ G)
      ((ι₀ ≫ G).app _ (k, top)) := by
    intro k
    rw [hG₀, lift_const_familyMap]
    let Φ : Finset S ⥤ ULift.{u} (Fin 2) := incl ⋙ (position (k : S)).monotone.functor
    let L : ULift.{u} (Fin 2) → Finset S := fun i => if i.down = 0 then ∅ else {(k : S)}
    have gc : GaloisConnection L fun s : Finset S => (position (k : S)) (s : Q) := by
      rintro ⟨i⟩ s
      fin_cases i
      · simp only [L]
        exact ⟨fun _ => ULift.up_le.2 (Fin.zero_le _), fun _ => Finset.empty_subset _⟩
      · by_cases hk : (k : S) ∈ s <;> simp [L, position, hk]
    let t : ULift.{u} (Fin 2) := ⟨1⟩
    have ht : IsTerminal t :=
      IsTerminal.ofUniqueHom (fun i => homOfLE (ULift.up_le.2 (Fin.le_last i.down)))
        fun _ _ => Subsingleton.elim _ _
    let β : 𝟭 (ULift.{u} (Fin 2)) ⟶ (Functor.const _).obj t := { app := fun i => ht.from i }
    have hc := isColimitCocone_precomp_of_adjunction_of_isTerminal (Φ := Φ)
      (GaloisConnection.adjunction gc) ht β
      (D k)
    rw [← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy] at hc
    rw [← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight,
      nerveHomotopy_eq_of_preorder (Functor.whiskerRight α _) (Functor.whiskerLeft Φ β)
        (fun _ => rfl) (fun _ => rfl)]
    have hv : H.app (op ⦋0⦌) (k, top) = (D k).app (op ⦋0⦌) (nerveEquiv.symm t) :=
      congrArg ((D k).app _) (ComposableArrows.ext₀ rfl)
    rw [hv]
    exact hc
  have hcol := isColimitCocone_comp_colimitFamily G a hG₁ hG hQ top hQ₁ hk
  have : Small.{w} (Finset S) :=
    small_of_surjective (f := fun l : List (Shrink.{w} S) =>
      (l.map (equivShrink S).symm).toFinset) fun T =>
        ⟨T.toList.map (equivShrink S), by simp [List.map_map, Function.comp_def]⟩
  obtain ⟨s, g, ℓ, hℓ, hf⟩ := hcol.exists_factor_of_isCardinalCompact hx
    (fun n => SSet.small_nerve_obj (Finset S) n)
    ((SSet.isCardinalFiltered_nerve_iff_bddAbove _).2 fun T hT =>
      (Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hT)).bddAbove)
    ⟨nerveEquiv.symm ∅⟩ f
  let q : (nerve Q) _⦋0⦌ := (ι₀ ≫ hQ).app _ s
  refine ⟨nerveEquiv s, Truncated.HomotopyCategory.mk ((ι₀ ≫ hQ ≫ a).app _ s),
    Truncated.HomotopyCategory.homMk g.toTruncated,
    Truncated.HomotopyCategory.homMk ℓ.toTruncated, hf, fun Z m m' hm => ?_⟩
  -- compare on the summands of the stage
  let η : Δ[1] ⟶ nerve Q := lift (SSet.const s) (𝟙 Δ[1]) ≫ hQ
  obtain ⟨Ls⟩ := nonempty_isColimit_cofan (hG q)
  refine Cofan.IsColimit.hom_ext Ls _ _ fun k => ?_
  change (_ ≫ _ ≫ m) = (_ ≫ _ ≫ m')
  let hs := hG q
  let legs := leg hs k
  let Ψ : Δ[1] ⊗ Δ[1] ⟶ C := lift (SSet.const (k : (sset S) _⦋0⦌)) η ▷ Δ[1] ≫ G
  have hη₀ : stdSimplex.δ (1 : Fin 2) ≫ η = SSet.const q := by
    rw [stdSimplex.δ_one_eq_const, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
    rw [show lift (SSet.const s) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ _) ≫ ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₀_fst,
        Category.comp_id]) (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const]),
      Category.assoc, const_comp]
  have hη₁ : stdSimplex.δ (0 : Fin 2) ≫ η = SSet.const top := by
    rw [stdSimplex.δ_zero_eq_const, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
    rw [show lift (SSet.const s) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ _) ≫ ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₁_fst,
        Category.comp_id]) (by rw [lift_snd, Category.assoc, ι₁_snd, comp_const]),
      Category.assoc, hQ₁, comp_const]
  let d : Edge ((ι₀ ≫ lift (𝟙 _) (SSet.const q) ▷ Δ[1] ≫ G).app _ k) (p.app _ k) := Edge.mk
    (SSet.yonedaEquiv (lift (SSet.const k) η ≫ H))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, comp_const, hη₀,
        ι₀_comp_assoc, hG₀]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, comp_const, hη₁,
        ← hp, show ι₀ ≫ h = lift (𝟙 _) (SSet.const top) ≫ H by rw [ι₀_comp_assoc, hG₀]]
      rfl)
  let rgt : Edge (p.app _ k) (a.app _ top) :=
    Edge.mk (leg hh k).edge ((leg hh k).src_eq.trans (by rw [hp])) (leg hh k).tgt_eq
  let ℓ' : Edge ((ι₀ ≫ hQ ≫ a).app _ s) (a.app _ top) := Edge.mk ℓ.edge ℓ.src_eq ℓ.tgt_eq
  have htop : d.edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Ψ) := by
    change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
    rw [← hG₀, ← Category.assoc (lift (𝟙 (Δ[1] : SSet.{u})) _), lift_whiskerRight, Category.id_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, ι₀_fst, Category.comp_id, lift_fst]
    · rw [Category.assoc, ι₀_snd, comp_const, lift_snd]
  have hvert : ∀ (i : Fin 2) (v : (nerve Q) _⦋0⦌),
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ η = SSet.const v →
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ Ψ =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ lift (𝟙 _) (SSet.const v) ▷ Δ[1] ≫ G := by
    intro i v hv
    rw [← Category.assoc, lift_whiskerRight, ← Category.assoc (lift (SSet.const k) _),
      lift_whiskerRight, comp_lift, comp_lift, hv, comp_const, comp_const, Category.comp_id]
  have hend : ∀ (i : Fin 2) (v : (nerve Q) _⦋0⦌),
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ η = SSet.const v →
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ η = SSet.const v :=
    fun i v hv => by
      have := congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ ·) hv
      simp only [← Category.assoc, comp_const] at this
      exact this
  have hη₀' := hend 0 q (by rw [← stdSimplex.δ_one_eq_const]; exact hη₀)
  have hη₁' := hend 1 top (by rw [← stdSimplex.δ_zero_eq_const]; exact hη₁)
  have hright : rgt.edge =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Ψ) :=
    (congrArg SSet.yonedaEquiv (hvert 1 top hη₁')).symm
  have hbot : ℓ'.edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Ψ) := by
    change ℓ.edge = _
    rw [hℓ, ← Category.assoc (lift (𝟙 (Δ[1] : SSet.{u})) _), lift_whiskerRight, Category.id_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [show lift (lift (SSet.const (k : (sset S) _⦋0⦌)) η)
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        lift (SSet.const k) η ≫ ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, ι₁_fst, Category.comp_id,
        lift_fst]) (by rw [Category.assoc, ι₁_snd, comp_const, lift_snd]),
      Category.assoc, hG₁, lift_snd_assoc, Category.assoc]
  let diag : Edge ((ι₀ ≫ lift (𝟙 _) (SSet.const q) ▷ Δ[1] ≫ G).app _ k) (a.app _ top) := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ Ψ))
    (by
      rw [← d.src_eq, htop, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_one_eq_const]
      simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id])
    (by
      rw [← ℓ'.tgt_eq, hbot, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_zero_eq_const]
      simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id])
  obtain ⟨h₁, h₂⟩ := homMk_square Ψ d rgt legs ℓ' diag htop hright
    (congrArg SSet.yonedaEquiv (hvert 0 q hη₀')).symm hbot rfl
  have hsq : ∀ μ : Truncated.HomotopyCategory.mk (a.app _ top) ⟶ Z,
      Truncated.HomotopyCategory.homMk legs.toTruncated ≫
          Truncated.HomotopyCategory.homMk ℓ'.toTruncated ≫ μ =
        Truncated.HomotopyCategory.homMk d.toTruncated ≫
          Truncated.HomotopyCategory.homMk rgt.toTruncated ≫ μ := fun μ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ) (h₂.trans h₁.symm)).trans
      (Category.assoc _ _ _))
  by_cases hks : (k : S) ∈ nerveEquiv s
  · refine (hsq m).trans (Eq.trans ?_ (hsq m').symm)
    refine congrArg (_ ≫ ·) ?_
    have hkm := hm k hks
    have key : ∀ {b b' : C _⦋0⦌} (hb : b' = b) (r : Edge b (a.app _ top)) (r' : Edge b' (a.app _ top)),
        r'.edge = r.edge →
        Truncated.HomotopyCategory.homMk r.toTruncated ≫ m =
          Truncated.HomotopyCategory.homMk r.toTruncated ≫ m' →
        Truncated.HomotopyCategory.homMk r'.toTruncated ≫ m =
          Truncated.HomotopyCategory.homMk r'.toTruncated ≫ m' := by
      intro b b' hb r r' hr h
      subst hb
      rw [SSet.Edge.ext hr]
      exact h
    exact key (by rw [hp]) (leg hh k) rgt rfl hkm
  · refine IsZero.eq_of_src ?_ _ _
    have hsrc : (ι₀ ≫ lift (𝟙 _) (SSet.const q) ▷ Δ[1] ≫ G).app _ k = z := by
      rw [ι₀_comp_assoc, hG₀]
      refine Eq.trans ?_ (hD₀ k)
      refine congrArg ((D k).app _) (ComposableArrows.ext₀ ?_)
      change position (k : S) _ = _
      exact if_neg hks
    exact hsrc ▸ hz

end DiscreteDiagram

end InfinityCat
