import Canon.Lemmas.InfinityCat.Subdiagram.Products

/-!
# Small factorisations of transformations into product-preserving diagrams

Let `g : K ⟶ opIndex C` be a map from a small shape and `U` a diagram of spaces of shape `K`.
Every transformation from `U` to the restriction of a product-preserving diagram `p` along `g`
factors through a product-preserving subdiagram of `p` of bounded size.  As diagrams with values
in a small set of Kan complexes form a small set, this gives weakly initial small families of
such transformations.

## Main results

* `CoherentNerve.Subdiagram.small_diagrams`: diagrams with values in a small set form a small set.
* `CoherentNerve.Subdiagram.exists_bounded_transformations`: the factorisation.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace CoherentNerve.Subdiagram

section small

variable {K : SSet.{u + 1}}

/-- Diagrams of spaces on a small shape with values in a small set form a small set. -/
theorem small_diagrams (hK : ∀ n, Small.{u} (K.obj n)) (V : Set Kan.{u}) [Small.{u} V] :
    Small.{u} {p : K ⟶ SimplicialNerve Kan.{u} // ∀ a, objAt p a ∈ V} := by
  have : ∀ n, Small.{u} (K.obj n) := hK
  have hfin : ∀ α : Type, Small.{u} α := fun α => ⟨⟨ULift.{u} α, ⟨Equiv.ulift.symm⟩⟩⟩
  have := hfin SimplexCategoryᵒᵖ
  let β : Type (u + 1) := ∀ (n : SimplexCategoryᵒᵖ) (_ : K.obj n),
    Σ o : ULift.{u} (Fin (n.unop.len + 1)) → V, ∀ (i j : ULift.{u} (Fin (n.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ), (Chains i j).obj d → (sHom (o i).1 (o j).1).obj d
  refine small_of_injective (β := β) (f := fun p n σ =>
    ⟨fun i => ⟨_, p.2 (vert σ i)⟩, fun i j _ w => arrowValue p.1 σ i j w⟩) fun p q h => ?_
  refine Subtype.ext ?_
  ext n σ
  refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{u} (Fin _)))
    fun i j d w => ?_
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 (congrFun (congrFun h n) σ)
  have key : ∀ {ι : Type u} {T : ι → ι → Type u} (o o' : ι → V)
      (f : ∀ i j, T i j → (sHom (o i).1 (o j).1).obj d)
      (f' : ∀ i j, T i j → (sHom (o' i).1 (o' j).1).obj d), o = o' → HEq f f' →
      ∀ i j (t : T i j), (⟨_, _, f i j t⟩ : Σ A B : Kan.{u}, (sHom A B).obj d) =
        ⟨_, _, f' i j t⟩ := by
    intro ι T o o' f f' e hf i j t
    subst e
    cases eq_of_heq hf
    rfl
  refine (mk_arrowValue p.1 σ i.as j.as w).symm.trans
    ((key (T := fun i j => (Chains i j).obj d)
      (fun i => ⟨_, p.2 (vert σ i)⟩) (fun i => ⟨_, q.2 (vert σ i)⟩)
      (fun i j w => arrowValue p.1 σ i j w) (fun i j w => arrowValue q.1 σ i j w) h₁ ?_ i.as j.as
        w).trans (mk_arrowValue q.1 σ i.as j.as w))
  have key' : ∀ {ι : Type u} (o o' : ι → V) {T : SimplexCategoryᵒᵖ → ι → ι → Type u}
      (f : ∀ i j d, T d i j → (sHom (o i).1 (o j).1).obj d)
      (f' : ∀ i j d, T d i j → (sHom (o' i).1 (o' j).1).obj d), o = o' → HEq f f' →
      HEq (fun i j => f i j d) fun i j => f' i j d := by
    intro ι o o' T f f' e hf
    subst e
    cases eq_of_heq hf
    rfl
  exact key' _ _ (T := fun d i j => (Chains i j).obj d) _ _ h₁ h₂

end small

variable {C : Type} [Category.{u} C] {K : SSet.{u + 1}}

/-- The endpoint of the interval of a vertex of a cylinder. -/
abbrev level (v : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌) : Fin 2 :=
  stdSimplex.obj₀Equiv v.2

/-- The indices of seeds: the simplices of a cylinder between a vertex of the end `0` and one of
the end `1`, acting on simplices at the end `0`. -/
abbrev SeedIndex (U : K ⟶ SimplicialNerve Kan.{u}) : Type (u + 1) :=
  Σ q : {q : ActionIndex (K ⊗ (Δ[1] : SSet.{u + 1})) //
      level (vert q.2.1 q.2.2.1) = 0 ∧ level (vert q.2.1 q.2.2.2.1) ≠ 0},
    (objAt U (vert q.1.2.1 q.1.2.2.1).1).obj.obj q.1.2.2.2.2.2.2.1

/-- The map that pulls the vertices into the part between `i` and `j`. -/
def clamp {n : SimplexCategory} (i j : Fin (n.len + 1)) : n ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun x => max i (min x j),
    fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)⟩

/-- A simplex of a cylinder and its clamp to the part between two vertices at the end `1` have
the same value between them, and the clamp lies at the end `1`. -/
theorem exists_clamp (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u})
    {n : SimplexCategoryᵒᵖ} (σ : (K ⊗ (Δ[1] : SSet.{u + 1})).obj n)
    (i j : ULift.{u} (Fin (n.unop.len + 1))) (hi : level (vert σ i) ≠ 0) {d : SimplexCategoryᵒᵖ}
    (w : (Chains i j).obj d) :
    ∃ τ : K.obj n, vert ((ι₁ : K ⟶ K ⊗ Δ[1]).app n τ) i = vert σ i ∧
      vert ((ι₁ : K ⟶ K ⊗ Δ[1]).app n τ) j = vert σ j ∧
        (⟨_, _, arrowValue H σ i j w⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj d) =
          ⟨_, _, arrowValue (ι₁ ≫ H) τ i j w⟩ := by
  have hij : i.down ≤ j.down := (Chains.le_of_chain w : i ≤ j)
  let c : n.unop ⟶ n.unop := clamp i.down j.down
  have hc : ∀ x, i.down ≤ c.toOrderHom x := fun x => le_max_left _ _
  refine ⟨K.map c.op σ.1, ?_⟩
  have hσ : (ι₁ : K ⟶ K ⊗ Δ[1]).app n (K.map c.op σ.1) = (K ⊗ Δ[1]).map c.op σ := by
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun x => ?_)
    have h₁ : stdSimplex.asOrderHom σ.2 i.down = 1 := by
      refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h => hi ?_
      exact h
    refine (le_antisymm (Fin.le_last _) ?_).symm
    exact (le_of_eq h₁.symm).trans ((stdSimplex.asOrderHom σ.2).monotone (hc x))
  have hfix : ∀ x : ULift.{u} (Fin (n.unop.len + 1)), i ≤ x → x ≤ j →
      c.toOrderHom.uliftMap x = x := fun x hx hx' => by
    refine ULift.ext _ _ ?_
    change max i.down (min x.down j.down) = x.down
    rw [min_eq_left (show x.down ≤ j.down from hx'), max_eq_right (show i.down ≤ x.down from hx)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hσ, vert_map]
    exact congrArg (vert σ) (hfix i le_rfl hij)
  · rw [hσ, vert_map]
    exact congrArg (vert σ) (hfix j hij le_rfl)
  · refine (mk_arrowValue H σ i j w).trans ?_
    refine Eq.trans ?_ (((mk_arrowValue_comp (p := H) ι₁ (K.map c.op σ.1) i j w)).trans
      ((congrArg (fun z => (⟨_, _, arrowValue H z i j w⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj d))
        hσ))).symm
    refine Eq.trans ?_ ((mk_arrowValue_map H c.op σ i j w).trans (mk_arrowValue H σ _ _ _)).symm
    refine congrArg (fun t => chainValue (valueAt H σ) d t) (Chains.sigma_push_eq _ w ?_).symm
    exact fun k x hx => hfix x ((w.obj k).left_le x hx) ((w.obj k).le_right x hx)

variable (g : K ⟶ opIndex C) {T Z : Type u} (P : T → ProductShape C) (pt : Z → C)

/-- The family on a cylinder that is the identity at the end `0` and `F` along `g` at the end
`1`. -/
def transformationFamily {p : opIndex C ⟶ SimplicialNerve Kan.{u}}
    {H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u}} (F : Family p)
    (h : ∀ v, level v ≠ 0 → objAt p (g.app _ v.1) = objAt H v) : Family H where
  obj v := if level v = 0 then objAt H v else F.obj (g.app _ v.1)
  hom v :=
    if hv : level v = 0 then eqToHom (if_pos hv)
    else eqToHom (if_neg hv) ≫ F.hom (g.app _ v.1) ≫ eqToHom (h v hv)

variable {g} in
/-- The values of `transformationFamily` at the end `0`. -/
theorem mk_transformationFamily_hom_zero {p : opIndex C ⟶ SimplicialNerve Kan.{u}}
    {H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u}} (F : Family p)
    (h : ∀ v, level v ≠ 0 → objAt p (g.app _ v.1) = objAt H v)
    (v : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌) (hv : level v = 0) :
    (⟨_, _, (transformationFamily g F h).hom v⟩ : Σ A B : Kan.{u}, A ⟶ B) = ⟨_, _, 𝟙 (objAt H v)⟩ := by
  have key : ∀ {A A' : Kan.{u}} (e : A = A') (f : A ⟶ A'), f = eqToHom e →
      (⟨A, A', f⟩ : Σ A B : Kan.{u}, A ⟶ B) = ⟨A', A', 𝟙 A'⟩ := fun e f hf => by
    subst e hf; rw [eqToHom_refl]
  exact key (if_pos hv) _ (dif_pos (c := level v = 0) hv)

variable {g} in
/-- The values of `transformationFamily` at the end `1`. -/
theorem mk_transformationFamily_hom_one {p : opIndex C ⟶ SimplicialNerve Kan.{u}}
    {H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u}} (F : Family p)
    (h : ∀ v, level v ≠ 0 → objAt p (g.app _ v.1) = objAt H v)
    (v : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌) (hv : level v ≠ 0) :
    (⟨_, _, (transformationFamily g F h).hom v⟩ : Σ A B : Kan.{u}, A ⟶ B) =
      ⟨_, _, F.hom (g.app _ v.1)⟩ := by
  have key : ∀ {A A' B B' : Kan.{u}} (e : A = A') (e' : B' = B) (f : A' ⟶ B') (f' : A ⟶ B),
      f' = eqToHom e ≫ f ≫ eqToHom e' →
      (⟨A, B, f'⟩ : Σ A B : Kan.{u}, A ⟶ B) = ⟨A', B', f⟩ := fun e e' f f' hf => by
    subst e e' hf; simp
  exact key (if_neg hv) (h v hv) _ _ (dif_neg (c := level v = 0) hv)

/-- A small set of Kan complexes bounds factorisations of transformations from `U` to
restrictions of product-preserving diagrams. -/
theorem exists_bounded_transformations (hK : ∀ n, Small.{u} (K.obj n))
    (U : K ⟶ SimplicialNerve Kan.{u}) :
    ∃ V : Set Kan.{u}, Small.{u} V ∧ ∀ (p : opIndex C ⟶ SimplicialNerve Kan.{u})
      (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u}), ι₀ ≫ H = U → ι₁ ≫ H = g ≫ p →
      (∀ t, TakesToProduct p (P t).inl (P t).inr) → (∀ z, TakesToPoint p (pt z)) →
      ∃ (p' : opIndex C ⟶ SimplicialNerve Kan.{u})
        (H' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u})
        (Q : opIndex C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve Kan.{u})
        (S : (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ Δ[1] ⟶ SimplicialNerve Kan.{u}),
        (∀ a, objAt p' a ∈ V) ∧ (∀ t, TakesToProduct p' (P t).inl (P t).inr) ∧
        (∀ z, TakesToPoint p' (pt z)) ∧ ι₀ ≫ H' = U ∧ ι₁ ≫ H' = g ≫ p' ∧
        ι₀ ≫ Q = p' ∧ ι₁ ≫ Q = p ∧ ι₀ ≫ S = H' ∧ ι₁ ≫ S = H ∧
        (ι₀ ▷ Δ[1]) ≫ S = fst K Δ[1] ≫ U ∧ (ι₁ ▷ Δ[1]) ≫ S = (g ▷ Δ[1]) ≫ Q := by
  have : ∀ n, Small.{u} (K.obj n) := hK
  have hfin : ∀ α : Type, Small.{u} α := fun α => ⟨⟨ULift.{u} α, ⟨Equiv.ulift.symm⟩⟩⟩
  have := hfin SimplexCategoryᵒᵖ
  have : ∀ n, Small.{u} ((Δ[1] : SSet.{u + 1}).obj n) := fun n =>
    small_of_injective (β := ULift.{u} (Fin (n.unop.len + 1) →o Fin 2))
      (f := fun s => ⟨stdSimplex.asOrderHom s⟩) fun s s' h =>
        SSet.stdSimplex.ext _ _ fun x => congrArg (fun r : ULift.{u} (Fin (n.unop.len + 1) →o Fin 2) => r.down x) h
  have : ∀ n, Small.{u} ((K ⊗ (Δ[1] : SSet.{u + 1})).obj n) := fun n =>
    small_of_injective (β := K.obj n × (Δ[1] : SSet.{u + 1}).obj n) (f := fun x => (x.1, x.2))
      fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hseed : Small.{u} (SeedIndex U) := inferInstance
  obtain ⟨V, hV, key⟩ := exists_bounded_products C (Shrink.{u} (SeedIndex U)) T Z
    P pt
  refine ⟨V, hV, fun p H hH₀ hH₁ hP hpt => ?_⟩
  classical
  have hobj₀ : ∀ v : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌, level v = 0 →
      objAt U v.1 = objAt H v := by
    rintro ⟨a, t⟩ ht
    obtain rfl : t = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective
      (ht.trans (Equiv.apply_symm_apply _ _).symm)
    rw [← hH₀]
    rfl
  have hobj₁ : ∀ v : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌, level v ≠ 0 →
      objAt p (g.app _ v.1) = objAt H v := by
    rintro ⟨a, t⟩ ht
    obtain rfl : t = stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective
      (((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left ht).trans (Equiv.apply_symm_apply _ _).symm)
    refine (congrArg (fun φ => objAt φ a) hH₁.symm).trans ?_
    rfl
  let seed : SeedIndex U → Element p := fun q =>
    ⟨g.app _ (vert q.1.1.2.1 q.1.1.2.2.2.1).1, q.1.1.2.2.2.2.2.2.1,
      (eqToHom (hobj₁ _ q.1.2.2).symm).hom.app _
        ((arrowValue H q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.2.1).app _
          q.1.1.2.2.2.2.2.2.2 ((eqToHom (hobj₀ _ q.1.2.1)).hom.app _ q.2))⟩
  obtain ⟨F, hF, hFV, hinj, hseed', hFP, hFpt⟩ :=
    key p hP hpt fun o => seed ((equivShrink (SeedIndex U)).symm o)
  let G : Family H := transformationFamily g F hobj₁
  have hGinj : ∀ v e, Function.Injective ((G.hom v).hom.app e) := by
    intro v e
    have key : ∀ {A P A' P' : Kan.{u}} {f : A ⟶ P} {f' : A' ⟶ P'},
        (⟨A, P, f⟩ : Σ A B : Kan.{u}, A ⟶ B) = ⟨A', P', f'⟩ →
        Function.Injective (f'.hom.app e) → Function.Injective (f.hom.app e) := by
      intro A P A' P' f f' h
      obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
      cases eq_of_heq h₂
      exact id
    by_cases hv : level v = 0
    · exact key (mk_transformationFamily_hom_zero F hobj₁ v hv) Function.injective_id
    · exact key (mk_transformationFamily_hom_one F hobj₁ v hv) (hinj _ e)
  have hom_at : ∀ {a a' : (opIndex C) _⦋0⦌}, a = a' →
      (⟨_, _, F.hom a⟩ : Σ A B : Kan.{u}, A ⟶ B) = ⟨_, _, F.hom a'⟩ := by
    rintro a a' rfl; rfl
  have hG : G.IsClosed := by
    refine ⟨fun v _ _ _ _ h => eq_of_sComp_eq_of_injective _ (hGinj v) h, fun n σ i j d w => ?_⟩
    have hle : level (vert σ i) ≤ level (vert σ j) :=
      (stdSimplex.asOrderHom σ.2).monotone (Chains.le_of_chain w : i ≤ j)
    by_cases hi : level (vert σ i) = 0 <;> by_cases hj : level (vert σ j) = 0
    · exact exists_lift_congr (mk_transformationFamily_hom_zero F hobj₁ _ hi)
        (mk_transformationFamily_hom_zero F hobj₁ _ hj) rfl
        ⟨arrowValue H σ i j w, ((congrArg (sComp _) (constSimplex_id _ d)).trans
          (sComp_id _)).trans ((congrArg (fun z => sComp z _) (constSimplex_id _ d)).trans
            (sId_comp _)).symm⟩
    · refine exists_lift_congr (mk_transformationFamily_hom_zero F hobj₁ _ hi)
        (mk_transformationFamily_hom_one F hobj₁ _ hj)
        (x' := sCast rfl (hobj₁ _ hj).symm (arrowValue H σ i j w)) (mk_sCast _ _ _).symm ?_
      obtain ⟨y, hy⟩ := exists_sComp_eq_of_mem_range (F.hom (g.app _ (vert σ j).1)) (hinj _)
        (sCast rfl (hobj₁ _ hj).symm (arrowValue H σ i j w)) fun e f z => by
          let q : SeedIndex U := ⟨⟨⟨n, σ, i, j, d, w, e, f⟩, hi, hj⟩,
            (eqToHom (hobj₀ _ hi).symm).hom.app e z⟩
          have h : ∃ z', (F.hom (g.app _ (vert σ j).1)).hom.app e z' = (seed q).2.2 := by
            have h' := hseed' (equivShrink (SeedIndex U) q)
            simp only [Equiv.symm_apply_apply] at h'
            exact h'
          have key : ∀ {P Q P' Q' : Kan.{u}} (hP : P' = P) (hQ : Q = Q') (hP' : P' = P)
              (x : (sHom P Q).obj d) (z : P.obj.obj e),
              (sCast rfl hQ x).app e f z =
                (eqToHom hQ).hom.app e (x.app e f ((eqToHom hP').hom.app e
                  ((eqToHom hP.symm).hom.app e z))) := by
            intro P Q P' Q' hP hQ hP' x z
            subst hP hQ
            rfl
          obtain ⟨z', hz'⟩ := h
          -- unfolded first: comparing with `seed q` in one step is very slow
          dsimp only [seed, q] at hz'
          have hk := key (hobj₀ _ hi) (hobj₁ _ hj).symm (hobj₀ _ hi) (arrowValue H σ i j w) z
          exact ⟨z', hz'.trans hk.symm⟩
      exact ⟨y, hy.trans ((congrArg (fun z => sComp z _) (constSimplex_id _ d)).trans
        (sId_comp _)).symm⟩
    · exact absurd (le_antisymm (hj ▸ hle) (Fin.zero_le _)) hi
    · obtain ⟨τ, hτi, hτj, hval⟩ := exists_clamp H σ i j hi w
      have h₁ : (⟨_, _, arrowValue (ι₁ ≫ H) τ i j w⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj d) =
          ⟨_, _, arrowValue p (g.app n τ) i j w⟩ := by
        rw [hH₁]
        exact mk_arrowValue_comp g τ i j w
      have hvert : ∀ k, (vert ((ι₁ : K ⟶ K ⊗ Δ[1]).app n τ) k).1 = vert τ k := fun _ => rfl
      refine exists_lift_congr
        ((mk_transformationFamily_hom_one F hobj₁ _ hi).trans (hom_at ?_))
        ((mk_transformationFamily_hom_one F hobj₁ _ hj).trans (hom_at ?_))
        (hval.trans h₁) (hF.exists_lift n (g.app n τ) i j d w)
      · rw [← hτi, hvert]
        exact NatTrans.naturality_apply g _ τ
      · rw [← hτj, hvert]
        exact NatTrans.naturality_apply g _ τ
  refine ⟨diagramMap hF, diagramMap hG, cylinder hF, cylinder hG, fun a => ?_, hFP, hFpt, ?_, ?_,
    ι₀_cylinder hF, ι₁_cylinder hF, ι₀_cylinder hG, ι₁_cylinder hG, ?_, ?_⟩
  · rw [objAt_diagramMap]
    exact hFV a
  · refine (comp_diagramMap hG ι₀).trans ((diagramMap_eq_self _ fun a => ?_).trans hH₀)
    exact mk_transformationFamily_hom_zero F hobj₁ ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ a)
      (Equiv.apply_symm_apply stdSimplex.obj₀Equiv 0)
  · refine (comp_diagramMap hG ι₁).trans
      ((diagramMap_congr _ (hF.comap g) hH₁ fun a => ?_).trans (comp_diagramMap hF g).symm)
    exact mk_transformationFamily_hom_one F hobj₁ ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ a)
      fun h => absurd ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv 1).symm.trans h) (by decide)
  · refine (comp_diagramMap hG.cylinder (ι₀ ▷ Δ[1])).trans
      ((diagramMap_eq_self _ fun a => ?_).trans ?_)
    · by_cases h : stdSimplex.obj₀Equiv a.2 = 0
      · refine (mk_cylinderFamily_hom_zero G _ a.2 h).trans ?_
        exact mk_transformationFamily_hom_zero F hobj₁ ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ a.1)
          (Equiv.apply_symm_apply stdSimplex.obj₀Equiv 0)
      · exact mk_cylinderFamily_hom_one G _ a.2 h
    · rw [← hH₀]
      ext n x
      rfl
  · refine (comp_diagramMap hG.cylinder (ι₁ ▷ Δ[1])).trans
      ((diagramMap_congr _ (hF.cylinder.comap (g ▷ Δ[1])) ?_ fun a => ?_).trans
        (comp_diagramMap hF.cylinder (g ▷ Δ[1])).symm)
    · have e : (ι₁ ▷ Δ[1]) ≫ fst (K ⊗ Δ[1]) Δ[1] = fst K Δ[1] ≫ (ι₁ : K ⟶ K ⊗ Δ[1]) := rfl
      rw [← Category.assoc, e, Category.assoc, hH₁]
      rfl
    · by_cases h : stdSimplex.obj₀Equiv a.2 = 0
      · refine (mk_cylinderFamily_hom_zero G _ a.2 h).trans
          ((mk_transformationFamily_hom_one F hobj₁ ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ a.1) fun h' => absurd
            ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv 1).symm.trans h') (by decide)).trans
            (mk_cylinderFamily_hom_zero F (g.app _ a.1) a.2 h).symm)
      · exact (mk_cylinderFamily_hom_one G _ a.2 h).trans
          ((congrArg (fun X : Kan.{u} => (⟨X, X, 𝟙 X⟩ : Σ A B : Kan.{u}, A ⟶ B))
            (hobj₁ ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ a.1) fun h' => absurd
              ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv 1).symm.trans h') (by decide)).symm).trans
            (mk_cylinderFamily_hom_one F (g.app _ a.1) a.2 h).symm)

end CoherentNerve.Subdiagram

end
