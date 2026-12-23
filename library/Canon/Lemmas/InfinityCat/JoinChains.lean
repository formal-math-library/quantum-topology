import Canon.Lemmas.InfinityCat.CoherentFamily
import Canon.Lemmas.InfinityCat.ConeRestriction

/-!
# Coherent families on a join

A chain of the join `Δ[n + 1] ⋆ P` is a face of the chain of all levels followed by a chain of
`P`, or it misses a level.  So a coherent family on the faces that miss a level extends to the
join as soon as compatible coherent diagrams on the chains of all levels, followed by a chain of
`P` or by nothing, extend it.

## Main definitions and results

* `InfinityCat.ConeCylinder.joinFaces`, `InfinityCat.ConeCylinder.starChain`,
  `InfinityCat.ConeCylinder.joinChain`;
* `InfinityCat.ConeCylinder.exists_join_family`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace Chains

variable {J K L : Type v} [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- Pushing chains forward is functorial. -/
theorem push_push (f : J →o K) (g : K →o L) {a b : J} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : push g (push f s) = push (g.comp f) s :=
  ext fun _ => (Set.image_image g f _)

end Chains

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- A coherent diagram pulled back along a monotone map, with equal objects. -/
noncomputable def Diagram.pullback {obj : K → C} {obj' : J → C} (T : Diagram obj) (f : J →o K)
    (h : ∀ a, obj (f a) = obj' a) : Diagram obj' where
  app a b d s := sCast (h a) (h b) (T.app (f a) (f b) d (Chains.push f s))
  app_map a b _ _ θ s :=
    (congrArg (sCast _ _) ((congrArg (T.app _ _ _) (Chains.ext fun _ => rfl)).trans
      (T.app_map (f a) (f b) θ (Chains.push f s)))).trans (sCast_map _ _ θ _).symm
  app_id a d := by
    refine (congrArg (sCast _ _) ((congrArg (T.app _ _ _) (Chains.ext fun _ => ?_)).trans
      (T.app_id (f a) d))).trans (sCast_sId _ d)
    exact Set.image_singleton
  app_comp a c b d s t := by
    refine (congrArg (sCast _ _) ((congrArg (T.app _ _ _) (Chains.ext fun _ => ?_)).trans
      (T.app_comp (f a) (f c) (f b) d (Chains.push f s) (Chains.push f t)))).trans
        (sComp_sCast _ _ _ _ _).symm
    exact Set.image_union f _ _

end CoherentNerve

namespace InfinityCat.ConeCylinder

variable {P : Type u} [Category.{v} P] {n m l : ℕ}

/-- The chains of the join that miss a level at the cone point. -/
abbrev joinFaces (P : Type u) [Category.{v} P] (n : ℕ) :
    (nerve (WithInitial P × Fin (n + 2))).Subcomplex :=
  punctured P (n + 1) ⊓ join P (n + 1)

/-- The vertices that come before a chain of `P`, collapsed to a cone point. -/
def toBase (n m : ℕ) : Fin (n + 1 + (m + 1) + 1) →o Fin (m + 2) where
  toFun k := ⟨k.val - (n + 1), by omega⟩
  monotone' a b h := Nat.sub_le_sub_right (show a.val ≤ b.val from h) _

/-- The levels of the vertices. -/
def toLevelIndex (n m : ℕ) : Fin (n + 1 + (m + 1) + 1) →o Fin (n + 2) where
  toFun k := ⟨min k.val (n + 1), by omega⟩
  monotone' a b h := min_le_min (show a.val ≤ b.val from h) le_rfl

/-- The cone on a simplex, in the category of its vertices with an initial object. -/
def conePoint (m : ℕ) : Fin (m + 2) → WithInitial (Fin (m + 1)) :=
  Fin.cases .star .of

/-- The morphisms of the vertices of a simplex with an initial object are unique. -/
instance (m : ℕ) (X Y : WithInitial (Fin (m + 1))) : Subsingleton (X ⟶ Y) := by
  rcases X with a | _ <;> rcases Y with b | _
  · exact inferInstanceAs (Subsingleton (a ⟶ b))
  · exact ⟨fun f => (WithInitial.false_of_to_star f).elim⟩
  · exact ⟨fun f g => WithInitial.starInitial.hom_ext f g⟩
  · exact ⟨fun f g => WithInitial.starInitial.hom_ext f g⟩

/-- A morphism between vertices of the cone. -/
def conePointMap : ∀ {a b : Fin (m + 2)}, a ≤ b → (conePoint m a ⟶ conePoint m b) := fun {a b} =>
  Fin.cases (motive := fun a => a ≤ b → (conePoint m a ⟶ conePoint m b))
    (fun _ => WithInitial.starInitial.to _)
    (fun a => Fin.cases (motive := fun b => a.succ ≤ b → (conePoint m a.succ ⟶ conePoint m b))
      (fun h => absurd (le_antisymm h (Fin.zero_le _)) (Fin.succ_ne_zero a))
      (fun _ h => WithInitial.incl.map (homOfLE (Fin.succ_le_succ_iff.1 h))) b) a

/-- The vertices of the cone on a simplex, as a functor. -/
def conePointFunctor (m : ℕ) : Fin (m + 2) ⥤ WithInitial (Fin (m + 1)) where
  obj := conePoint m
  map f := conePointMap (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The chain of all levels at the cone point. -/
def starChain (P : Type u) [Category.{v} P] (n : ℕ) :
    ComposableArrows (WithInitial P × Fin (n + 2)) (n + 1) :=
  ((Functor.const _).obj (WithInitial.star : WithInitial P)).prod' (𝟭 _)

/-- The chain of all levels at the cone point followed by a chain of `P`. -/
def joinChain (n : ℕ) (ρ : ComposableArrows P m) :
    ComposableArrows (WithInitial P × Fin (n + 2)) (n + 1 + (m + 1)) :=
  ((toBase n m).monotone.functor ⋙ conePointFunctor m ⋙ WithInitial.map ρ).prod'
    (toLevelIndex n m).monotone.functor

/-- The inclusion of the levels. -/
def levelsIncl (n m : ℕ) : ⦋n + 1⦌ ⟶ ⦋n + 1 + (m + 1)⦌ :=
  SimplexCategory.mkHom ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => h⟩

/-- The inclusion of the chain of `P`. -/
def baseIncl (n m : ℕ) : ⦋m⦌ ⟶ ⦋n + 1 + (m + 1)⦌ :=
  SimplexCategory.mkHom ⟨fun k => ⟨n + 2 + k.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

/-- A map of chains of `P`, extended by the levels. -/
def joinMap (n : ℕ) (g : ⦋l⦌ ⟶ ⦋m⦌) : ⦋n + 1 + (l + 1)⦌ ⟶ ⦋n + 1 + (m + 1)⦌ :=
  let g' : Fin (l + 1) →o Fin (m + 1) := g.toOrderHom
  SimplexCategory.mkHom
    ⟨fun k => if h : k.val ≤ n + 1 then ⟨k.val, by omega⟩
      else ⟨n + 2 + (g' ⟨k.val - (n + 2), by omega⟩).val, by
        have := (g' ⟨k.val - (n + 2), by omega⟩).isLt
        omega⟩,
    fun a b (hab : a.val ≤ b.val) => by
      dsimp only
      split_ifs with ha hb hb
      · exact hab
      · exact Fin.mk_le_mk.2 (by omega)
      · exact absurd (hab.trans hb) ha
      · exact Fin.mk_le_mk.2 (Nat.add_le_add_left
          (g'.monotone (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hab _))) _)⟩

/-- The levels lie at the cone point. -/
theorem joinChain_obj_of_le (ρ : ComposableArrows P m) {k : Fin (n + 1 + (m + 1) + 1)}
    (hk : k.val ≤ n + 1) :
    (joinChain n ρ).obj k = (.star, ⟨k.val, by omega⟩) := by
  have h : toBase n m k = 0 := Fin.ext (Nat.sub_eq_zero_of_le hk)
  refine Prod.ext ?_ (Fin.ext (min_eq_left hk))
  change (WithInitial.map ρ).obj (conePoint m (toBase n m k)) = _
  rw [h]
  rfl

/-- The vertices after the levels are those of the chain of `P`, at the last level. -/
theorem joinChain_obj_of_eq (ρ : ComposableArrows P m) {k : Fin (n + 1 + (m + 1) + 1)}
    {i : Fin (m + 1)} (hk : k.val = n + 2 + i.val) :
    (joinChain n ρ).obj k = (.of (ρ.obj i), Fin.last (n + 1)) := by
  have h : toBase n m k = i.succ := Fin.ext (show k.val - (n + 1) = i.val + 1 by omega)
  refine Prod.ext ?_ (Fin.ext (min_eq_right (show n + 1 ≤ k.val by omega)))
  change (WithInitial.map ρ).obj (conePoint m (toBase n m k)) = _
  rw [h]
  rfl

/-- A chain of levels followed by a chain of `P` lies in the join. -/
theorem joinChain_mem (ρ : ComposableArrows P m) :
    joinChain n ρ ∈ (join P (n + 1)).obj (op ⦋n + 1 + (m + 1)⦌) := by
  intro (k : Fin (n + 1 + (m + 1) + 1)) hk
  by_cases h : k.val ≤ n + 1
  · exact absurd (congrArg Prod.fst (joinChain_obj_of_le ρ h)) hk
  · exact congrArg Prod.snd (joinChain_obj_of_eq ρ (i := ⟨k.val - (n + 2), by
      have := k.isLt; omega⟩) (show k.val = n + 2 + (k.val - (n + 2)) by omega))

/-- The chain of the levels lies in the join. -/
theorem starChain_mem : starChain P n ∈ (join P (n + 1)).obj (op ⦋n + 1⦌) :=
  fun _ h => absurd rfl h

/-- Chains of the cylinder with the same objects are equal if they have the same arrows between
objects of `P`. -/
theorem chain_ext {r : ℕ} {x y : ComposableArrows (WithInitial P × Fin (n + 2)) r}
    (h : ∀ k, x.obj k = y.obj k)
    (hm : ∀ a b (hab : a ≤ b), (x.obj a).1 ≠ .star →
      HEq (x.map (homOfLE hab)).1 (y.map (homOfLE hab)).1) : x = y := by
  refine CategoryTheory.Functor.ext h fun a b f => ?_
  have hab := leOfHom f
  obtain rfl : f = homOfLE hab := Subsingleton.elim _ _
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  have key : ∀ {A B A' B' : WithInitial P × Fin (n + 2)} (hA : A = A') (hB : B = B')
      (φ : A ⟶ B) (φ' : A' ⟶ B'), (A.1 ≠ .star → HEq φ.1 φ'.1) →
        φ.1 = (eqToHom hA ≫ φ' ≫ eqToHom hB.symm).1 := by
    intro A B A' B' hA hB φ φ' hh
    subst hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨A, a⟩ := A
    rcases A with A | _
    · exact eq_of_heq (hh (by simp))
    · exact WithInitial.starInitial.hom_ext _ _
  exact key (h a) (h b) _ _ fun hA => hm a b _ hA

/-- An arrow between images of vertices of the cone is the image of an arrow of the chain. -/
theorem map_joinChain_heq (ρ : ComposableArrows P m) {a b : Fin (n + 1 + (m + 1) + 1)}
    (hab : a ≤ b) {i j : Fin (m + 1)} (hij : i ≤ j) (ha : a.val = n + 2 + i.val)
    (hb : b.val = n + 2 + j.val) :
    HEq ((joinChain n ρ).map (homOfLE hab)).1 (WithInitial.incl.map (ρ.map (homOfLE hij))) := by
  change HEq ((WithInitial.map ρ).map ((conePointFunctor m).map
    ((toBase n m).monotone.functor.map (homOfLE hab)))) ((WithInitial.map ρ).map
      ((WithInitial.incl).map (homOfLE hij)))
  have hA : toBase n m a = i.succ := Fin.ext (show a.val - (n + 1) = i.val + 1 by omega)
  have hB : toBase n m b = j.succ := Fin.ext (show b.val - (n + 1) = j.val + 1 by omega)
  have key : ∀ {X Y X' Y' : WithInitial (Fin (m + 1))} (_ : X = X') (_ : Y = Y') (f : X ⟶ Y)
      (f' : X' ⟶ Y'), HEq ((WithInitial.map ρ).map f) ((WithInitial.map ρ).map f') := by
    rintro _ _ _ _ rfl rfl f f'
    rw [Subsingleton.elim f f']
  exact key (congrArg (conePoint m) hA) (congrArg (conePoint m) hB) _ _

/-- The pullback of the chain of levels and a chain of `P` along an extended map is that of the
pulled back chain. -/
theorem joinChain_whiskerLeft (ρ : ComposableArrows P m) (g : ⦋l⦌ ⟶ ⦋m⦌) :
    (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (joinMap n g)).toFunctor =
      joinChain n (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) := by
  have hle : ∀ k : Fin (n + 1 + (l + 1) + 1), k.val ≤ n + 1 →
      ((joinMap n g).toOrderHom k).val = k.val := fun k hk => congrArg Fin.val (dif_pos hk)
  have hgt : ∀ (k : Fin (n + 1 + (l + 1) + 1)) (i : Fin (l + 1)), k.val = n + 2 + i.val →
      ((joinMap n g).toOrderHom k).val = n + 2 + (g.toOrderHom i).val := fun k i hk => by
    refine (congrArg Fin.val (dif_neg (show ¬ k.val ≤ n + 1 by omega))).trans ?_
    exact congrArg (fun i : Fin (l + 1) => n + 2 + (g.toOrderHom i).val)
      (Fin.ext (show k.val - (n + 2) = i.val by omega))
  refine chain_ext (fun (k : Fin (n + 1 + (l + 1) + 1)) => ?_)
    fun (a b : Fin (n + 1 + (l + 1) + 1)) hab ha => ?_
  · change (joinChain n ρ).obj ((joinMap n g).toOrderHom k) = _
    by_cases h : k.val ≤ n + 1
    · rw [joinChain_obj_of_le ρ (by rw [hle k h]; exact h), joinChain_obj_of_le _ h]
      exact Prod.ext rfl (Fin.ext (hle k h))
    · have hk : k.val = n + 2 + (⟨k.val - (n + 2), by omega⟩ : Fin (l + 1)).val :=
        show k.val = n + 2 + (k.val - (n + 2)) by omega
      rw [joinChain_obj_of_eq ρ (hgt k _ hk), joinChain_obj_of_eq _ hk]
      rfl
  · have ha' : ¬ a.val ≤ n + 1 := fun h => ha (by
      change ((joinChain n ρ).obj ((joinMap n g).toOrderHom a)).1 = _
      rw [joinChain_obj_of_le ρ (by rw [hle a h]; exact h)])
    have hb' : ¬ b.val ≤ n + 1 := fun h => ha' (le_trans hab h)
    have haL : a.val < n + 1 + (l + 1) + 1 := a.isLt
    have hbL : b.val < n + 1 + (l + 1) + 1 := b.isLt
    have hA : a.val = n + 2 + (⟨a.val - (n + 2), by omega⟩ : Fin (l + 1)).val :=
      show a.val = n + 2 + (a.val - (n + 2)) by omega
    have hB : b.val = n + 2 + (⟨b.val - (n + 2), by omega⟩ : Fin (l + 1)).val :=
      show b.val = n + 2 + (b.val - (n + 2)) by omega
    have hij : (⟨a.val - (n + 2), by omega⟩ : Fin (l + 1)) ≤ ⟨b.val - (n + 2), by omega⟩ :=
      Fin.mk_le_mk.2 (Nat.sub_le_sub_right hab _)
    exact (map_joinChain_heq ρ ((joinMap n g).toOrderHom.monotone hab) (g.toOrderHom.monotone hij)
      (hgt a _ hA) (hgt b _ hB)).trans
      (map_joinChain_heq (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) hab hij hA hB).symm

/-- The levels of the chain of levels and a chain of `P`. -/
theorem joinChain_levelsIncl (ρ : ComposableArrows P m) :
    (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (levelsIncl n m)).toFunctor =
      starChain P n := by
  refine chain_ext (fun k => joinChain_obj_of_le ρ (Nat.lt_succ_iff.1 k.isLt))
    fun a b hab ha => absurd ?_ ha
  change ((joinChain n ρ).obj ((levelsIncl n m).toOrderHom a)).1 = _
  rw [joinChain_obj_of_le ρ (show a.val ≤ n + 1 from Nat.lt_succ_iff.1 a.isLt)]

/-- Pulling back twice is pulling back along the composite. -/
theorem whiskerLeft_whiskerLeft_toCat {A : Type*} [Category A] {r p : ℕ}
    (x : ComposableArrows A r) (a : ⦋p⦌ ⟶ ⦋r⦌) (b : ⦋l⦌ ⟶ ⦋p⦌) :
    (x.whiskerLeft (SimplexCategory.toCat.map a).toFunctor).whiskerLeft
        (SimplexCategory.toCat.map b).toFunctor =
      x.whiskerLeft (SimplexCategory.toCat.map (b ≫ a)).toFunctor :=
  rfl

/-- The first component of a chain that is pulled back twice. -/
theorem whiskerLeft_comp_fst {A B : Type*} [Category A] [Category B] {r p : ℕ}
    (x : ComposableArrows (A × B) r) (a : ⦋p⦌ ⟶ ⦋r⦌) (b : ⦋l⦌ ⟶ ⦋p⦌) :
    ComposableArrows.whiskerLeft
        (x.whiskerLeft (SimplexCategory.toCat.map a).toFunctor ⋙ CategoryTheory.Prod.fst A B)
        (SimplexCategory.toCat.map b).toFunctor =
      x.whiskerLeft (SimplexCategory.toCat.map (b ≫ a)).toFunctor ⋙ CategoryTheory.Prod.fst A B :=
  rfl

/-- A chain of the join at every level at the cone point only is a face of the chain of levels. -/
theorem exists_eq_starChain {r : ℕ} (x : ComposableArrows (WithInitial P × Fin (n + 2)) r)
    (hx : ∀ k, (x.obj k).1 = .star) :
    ∃ h : ⦋r⦌ ⟶ ⦋n + 1⦌,
      x = (starChain P n).whiskerLeft (SimplexCategory.toCat.map h).toFunctor :=
  ⟨SimplexCategory.Hom.mk ⟨fun k => (x.obj k).2, fun _ _ h => level_mono x h⟩,
    chain_ext (fun k => Prod.ext (hx k) rfl) fun a _ _ ha => absurd (hx a) ha⟩

/-- The map to the levels and the chain of `P` of a chain whose vertices from `b` on lie in `P`. -/
def joinIndex {r : ℕ} (x : ComposableArrows (WithInitial P × Fin (n + 2)) r) (b : Fin (r + 1)) :
    ⦋r⦌ ⟶ ⦋n + 1 + (r + 1)⦌ :=
  SimplexCategory.mkHom
    ⟨fun k => if k < b then ⟨((x.obj k).2).val, by
        have := ((x.obj k).2).isLt; omega⟩
      else ⟨n + 2 + k.val, by omega⟩,
    fun a c hac => by
      dsimp only
      split_ifs with ha hc hc
      · exact Fin.mk_le_mk.2 (level_mono x hac)
      · have := ((x.obj a).2).isLt
        exact Fin.mk_le_mk.2 (by omega)
      · exact absurd (lt_of_le_of_lt hac hc) ha
      · exact Fin.mk_le_mk.2 (Nat.add_le_add_left hac _)⟩

/-- The map of simplices that sends the vertices before `b` to `b`. -/
def raiseTo {r : ℕ} (b : Fin (r + 1)) : ⦋r⦌ ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => max k b, fun _ _ h => max_le_max h le_rfl⟩

/-- A chain of the join whose vertices from `b` on are exactly those in `P` is a face of the chain
of levels followed by a chain of `P`. -/
theorem eq_joinChain_joinIndex {r : ℕ} (x : ComposableArrows (WithInitial P × Fin (n + 2)) r)
    (hx : x ∈ (join P (n + 1)).obj (op ⦋r⦌)) (b : Fin (r + 1))
    (hb : ∀ k, (x.obj k).1 = .star ↔ k < b) (ρ : ComposableArrows P r)
    (hρ : (inclMap P).app (op ⦋r⦌) ρ =
      x.whiskerLeft (SimplexCategory.toCat.map (raiseTo b)).toFunctor ⋙ CategoryTheory.Prod.fst _ _) :
    x = (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (joinIndex x b)).toFunctor := by
  have hlt : ∀ k, k < b → ((joinIndex x b).toOrderHom k).val = ((x.obj k).2).val := fun k hk =>
    congrArg Fin.val (if_pos hk)
  have hge : ∀ k, ¬ k < b → ((joinIndex x b).toOrderHom k).val = n + 2 + k.val := fun k hk =>
    congrArg Fin.val (if_neg hk)
  have hmax : ∀ k, ¬ k < b → (raiseTo b).toOrderHom k = k := fun k hk => max_eq_left (not_lt.1 hk)
  refine chain_ext (fun k => ?_) fun a c hac ha => ?_
  · change _ = (joinChain n ρ).obj ((joinIndex x b).toOrderHom k)
    by_cases hk : k < b
    · rw [joinChain_obj_of_le ρ (by rw [hlt k hk]; exact Nat.lt_succ_iff.1 (x.obj k).2.isLt)]
      exact Prod.ext ((hb k).2 hk) (Fin.ext (hlt k hk).symm)
    · rw [joinChain_obj_of_eq ρ (i := k) (hge k hk)]
      refine Prod.ext ?_ (hx k fun h => hk ((hb k).1 h))
      have h := congrArg (fun F : ComposableArrows (WithInitial P) r => F.obj k) hρ
      refine Eq.trans ?_ h.symm
      exact congrArg (fun i => (x.obj i).1) (hmax k hk).symm
  · have hab : ¬ a < b := fun h => ha ((hb a).2 h)
    have hcb : ¬ c < b := fun h => hab (lt_of_le_of_lt hac h)
    refine HEq.trans ?_ (map_joinChain_heq ρ ((joinIndex x b).toOrderHom.monotone hac) hac
      (hge a hab) (hge c hcb)).symm
    have key : ∀ {F G : ComposableArrows (WithInitial P) r}, F = G →
        HEq (F.map (homOfLE hac)) (G.map (homOfLE hac)) := by
      rintro _ _ rfl
      rfl
    refine HEq.trans ?_ (key hρ).symm
    have key' : ∀ {a' c' : Fin (r + 1)} (h' : a' ≤ c'), a' = a → c' = c →
        HEq (x.map (homOfLE hac)).1 (x.map (homOfLE h')).1 := by
      rintro _ _ h' rfl rfl
      rfl
    exact key' ((raiseTo b).toOrderHom.monotone hac) (hmax a hab) (hmax c hcb)

/-- A chain with a vertex of `P` has a first one, and from there on it is a chain of `P`. -/
theorem exists_raiseTo {r : ℕ} (x : ComposableArrows (WithInitial P × Fin (n + 2)) r)
    (hx : ¬ ∀ k, (x.obj k).1 = .star) :
    ∃ p : Fin (r + 1) × ComposableArrows P r,
      (∀ k, (x.obj k).1 = .star ↔ k < p.1) ∧ (inclMap P).app (op ⦋r⦌) p.2 =
        x.whiskerLeft (SimplexCategory.toCat.map (raiseTo p.1)).toFunctor ⋙
          CategoryTheory.Prod.fst _ _ := by
  classical
  obtain ⟨c, hc⟩ := not_forall.1 hx
  let S := Finset.univ.filter fun k => (x.obj k).1 ≠ .star
  have hS : S.Nonempty := ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩⟩
  have hb : ∀ k, (x.obj k).1 = .star ↔ k < S.min' hS := fun k => by
    refine ⟨fun h => lt_of_not_ge fun hk => ?_, fun h => ?_⟩
    · exact (Finset.mem_filter.1 (S.min'_mem hS)).2 (fst_eq_star x hk h)
    · by_contra hk
      exact absurd (S.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)) (not_le.2 h)
  obtain ⟨y, hy⟩ := exists_inclMap_app (d := op ⦋r⦌)
    (x.whiskerLeft (SimplexCategory.toCat.map (raiseTo (S.min' hS))).toFunctor ⋙
      CategoryTheory.Prod.fst _ _ : ComposableArrows (WithInitial P) r) fun k h =>
    absurd ((hb (max k (S.min' hS))).1 h) (not_lt.2 (le_max_right k _))
  exact ⟨(S.min' hS, y), hb, hy⟩

section Glue

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {Q : Type (max u v)} [Category.{max u v} Q] {obj : WithInitial Q × Fin (n + 2) → C}

/-- Two simplices of mapping objects with their source and target, as values of a diagram on a
chain. -/
abbrev diagramValue {J : Type v} [LinearOrder J] {obj : J → C} (T : Diagram obj)
    {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) : Σ X Y : C, (sHom X Y).obj d :=
  ⟨_, _, T.app a b d s⟩

/-- Coherent diagrams on the chains of all levels, followed by a chain of `P` or not, that are
natural and extend a family on the faces give a family on the join. -/
theorem exists_join_family (F : CoherentNerve.Family (joinFaces Q n) obj)
    (T : Diagram fun i : ULift.{v} (Fin (n + 2)) => obj ((starChain Q n).obj i.down))
    (D : ∀ (m : ℕ) (ρ : ComposableArrows Q m),
      Diagram fun i : ULift.{v} (Fin (n + 1 + (m + 1) + 1)) => obj ((joinChain n ρ).obj i.down))
    (hD : ∀ (l m : ℕ) (g : ⦋l⦌ ⟶ ⦋m⦌) (ρ : ComposableArrows Q m) (i j d)
      (s : (Chains i j).obj d), diagramValue (D m ρ) (Chains.push (vertexMap (joinMap n g)) s) =
        diagramValue (D l (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor)) s)
    (hT : ∀ (m : ℕ) (ρ : ComposableArrows Q m) (i j d) (s : (Chains i j).obj d),
      diagramValue (D m ρ) (Chains.push (vertexMap (levelsIncl n m)) s) = diagramValue T s)
    (hFT : ∀ (r : ℕ) (h : ⦋r⦌ ⟶ ⦋n + 1⦌) (hh : (starChain Q n).whiskerLeft
      (SimplexCategory.toCat.map h).toFunctor ∈ (joinFaces Q n).obj (op ⦋r⦌)) (i j d)
      (s : (Chains i j).obj d), diagramValue T (Chains.push (vertexMap h) s) =
        ⟨_, _, F.app ⟨_, hh⟩ i j d s⟩)
    (hFD : ∀ (r m : ℕ) (ρ : ComposableArrows Q m) (h : ⦋r⦌ ⟶ ⦋n + 1 + (m + 1)⦌)
      (hh : (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∈
        (joinFaces Q n).obj (op ⦋r⦌)) (i j d)
      (s : (Chains i j).obj d), diagramValue (D m ρ) (Chains.push (vertexMap h) s) =
        ⟨_, _, F.app ⟨_, hh⟩ i j d s⟩) :
    ∃ G : CoherentNerve.Family (join Q (n + 1)) obj,
      (∀ (r : ℕ) (x : (join Q (n + 1)).obj (op ⦋r⦌))
        (hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)) (i j d) (s : (Chains i j).obj d),
          G.app x i j d s = F.app ⟨x.1, hx, x.2⟩ i j d s) ∧
      ∀ (r : ℕ) (x : (join Q (n + 1)).obj (op ⦋r⦌)) (i j d) (s : (Chains i j).obj d),
        (∃ hx, G.app x i j d s = F.app ⟨x.1, hx, x.2⟩ i j d s) ∨
          (∃ h : ⦋r⦌ ⟶ ⦋n + 1⦌, x.1 = (starChain Q n).whiskerLeft
              (SimplexCategory.toCat.map h).toFunctor ∧
            (⟨_, _, G.app x i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
              diagramValue T (Chains.push (vertexMap h) s)) ∨
          ∃ (m : ℕ) (ρ : ComposableArrows Q m) (h : ⦋r⦌ ⟶ ⦋n + 1 + (m + 1)⦌),
            x.1 = (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∧
            (⟨_, _, G.app x i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
              diagramValue (D m ρ) (Chains.push (vertexMap h) s) := by
  classical
  have hstar : ∀ {r : ℕ} {x : ComposableArrows (WithInitial Q × Fin (n + 2)) r},
      x ∉ (punctured Q (n + 1)).obj (op ⦋r⦌) → ∃ k, (x.obj k).1 = .star := fun {r x} h => by
    by_contra h'
    exact h ⟨0, fun k hk => h' ⟨k, congrArg Prod.fst hk⟩⟩
  -- the data of a chain outside the faces with a vertex in the base
  have hex : ∀ {r : ℕ} (x : ComposableArrows (WithInitial Q × Fin (n + 2)) r),
      (¬ ∀ k, (x.obj k).1 = .star) → ∃ p : Fin (r + 1) × ComposableArrows Q r,
        (∀ k, (x.obj k).1 = .star ↔ k < p.1) ∧ (inclMap Q).app (op ⦋r⦌) p.2 =
          x.whiskerLeft (SimplexCategory.toCat.map (raiseTo p.1)).toFunctor ⋙
            CategoryTheory.Prod.fst _ _ := exists_raiseTo
  choose data hdata₁ hdata₂ using @hex
  -- the diagram on a chain
  let E : ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌)),
      Diagram fun i : ULift.{v} (Fin (r + 1)) =>
        obj ((x.1 : ComposableArrows (WithInitial Q × Fin (n + 2)) r).obj i.down) := fun {r} x =>
    if hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌) then F.diagram ⟨x.1, hx, x.2⟩
    else if hP : ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star then
      T.pullback (vertexMap (exists_eq_starChain x.1 hP).choose) fun i =>
        congrArg (fun y : ComposableArrows _ r => obj (y.obj i.down))
          (exists_eq_starChain x.1 hP).choose_spec.symm
    else (D r (data x.1 hP).2).pullback (vertexMap (joinIndex x.1 (data x.1 hP).1)) fun i =>
      congrArg (fun y : ComposableArrows _ r => obj (y.obj i.down))
        (eq_joinChain_joinIndex x.1 x.2 _ (hdata₁ x.1 hP) _ (hdata₂ x.1 hP)).symm
  have hEF : ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌))
      (hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)) {i j d} (s : (Chains i j).obj d),
      (E x).app i j d s = F.app ⟨x.1, hx, x.2⟩ i j d s := by
    intro r x hx i j d s
    exact congrArg (fun G : Diagram _ => G.app i j d s) (dif_pos hx)
  have hET : ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌))
      (_ : x.1 ∉ (punctured Q (n + 1)).obj (op ⦋r⦌))
      (_ : ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star),
      ∃ h : ⦋r⦌ ⟶ ⦋n + 1⦌,
        x.1 = (starChain Q n).whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∧
        ∀ {i j d} (s : (Chains i j).obj d),
          diagramValue (E x) s = diagramValue T (Chains.push (vertexMap h) s) :=
    fun x hx hP => ⟨_, (exists_eq_starChain x.1 hP).choose_spec, fun {i j d} s =>
      (congrArg (fun G : Diagram _ => diagramValue G s) ((dif_neg hx).trans (dif_pos hP))).trans
        (mk_sCast _ _ _)⟩
  have hED : ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌))
      (_ : x.1 ∉ (punctured Q (n + 1)).obj (op ⦋r⦌))
      (_ : ¬ ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star),
      ∃ (b : Fin (r + 1)) (ρ : ComposableArrows Q r),
        (∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star ↔ k < b) ∧
        (inclMap Q).app (op ⦋r⦌) ρ = (x.1 : ComposableArrows _ r).whiskerLeft
          (SimplexCategory.toCat.map (raiseTo b)).toFunctor ⋙ CategoryTheory.Prod.fst _ _ ∧
        ∀ {i j d} (s : (Chains i j).obj d),
          diagramValue (E x) s = diagramValue (D r ρ) (Chains.push (vertexMap (joinIndex x.1 b)) s) :=
    fun x hx hP => ⟨_, _, hdata₁ x.1 hP, hdata₂ x.1 hP, fun {i j d} s =>
      (congrArg (fun G : Diagram _ => diagramValue G s) ((dif_neg hx).trans (dif_neg hP))).trans
        (mk_sCast _ _ _)⟩
  -- naturality
  have hnat : ∀ {l r : ℕ} (f : ⦋l⦌ ⟶ ⦋r⦌) (x : (join Q (n + 1)).obj (op ⦋r⦌)) {i j d}
      (s : (Chains i j).obj d), diagramValue (E x) (Chains.push (vertexMap f) s) =
        diagramValue (E ((join Q (n + 1) : SSet).map f.op x)) s := by
    intro l r f x i j d s
    let x' : (join Q (n + 1)).obj (op ⦋l⦌) := (join Q (n + 1) : SSet).map f.op x
    have hobj : ∀ k, (x'.1 : ComposableArrows _ l).obj k =
        (x.1 : ComposableArrows _ r).obj (f.toOrderHom k) := fun _ => rfl
    by_cases hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)
    · refine Eq.trans (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (hEF x hx _)) (Eq.trans ?_ (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
          (hEF x' ((punctured Q (n + 1)).map f.op hx) s)).symm)
      exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (F.app_face f ⟨x.1, hx, x.2⟩ i j d s)
    by_cases hx' : x'.1 ∈ (punctured Q (n + 1)).obj (op ⦋l⦌)
    · refine Eq.trans ?_ (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (hEF x' hx' s)).symm
      have key : ∀ (y : (joinFaces Q n).obj (op ⦋l⦌)), y.1 = x'.1 →
          (⟨_, _, F.app y i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
            ⟨_, _, F.app ⟨x'.1, hx', x'.2⟩ i j d s⟩ := fun y hy => by
        obtain rfl : y = ⟨x'.1, hx', x'.2⟩ := Subtype.ext hy
        rfl
      by_cases hP : ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star
      · obtain ⟨h, hh, hv⟩ := hET x hx hP
        have e : x'.1 = (starChain Q n).whiskerLeft (SimplexCategory.toCat.map (f ≫ h)).toFunctor :=
          congrArg (fun y : ComposableArrows _ r =>
            y.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) hh
        have hmem : (starChain Q n).whiskerLeft (SimplexCategory.toCat.map (f ≫ h)).toFunctor ∈
            (joinFaces Q n).obj (op ⦋l⦌) :=
          (congrArg (· ∈ (joinFaces Q n).obj (op ⦋l⦌)) e).mp ⟨hx', x'.2⟩
        refine ((hv _).trans ?_).trans (key ⟨_, hmem⟩ e.symm)
        rw [Chains.push_push]
        exact hFT l (f ≫ h) hmem i j d s
      · obtain ⟨b, ρ, hb, hρ, hv⟩ := hED x hx hP
        have e : x'.1 = (joinChain n ρ).whiskerLeft
            (SimplexCategory.toCat.map (f ≫ joinIndex x.1 b)).toFunctor :=
          congrArg (fun y : ComposableArrows _ r =>
            y.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)
            (eq_joinChain_joinIndex x.1 x.2 b hb ρ hρ)
        have hmem : (joinChain n ρ).whiskerLeft
            (SimplexCategory.toCat.map (f ≫ joinIndex x.1 b)).toFunctor ∈
              (joinFaces Q n).obj (op ⦋l⦌) :=
          (congrArg (· ∈ (joinFaces Q n).obj (op ⦋l⦌)) e).mp ⟨hx', x'.2⟩
        refine ((hv _).trans ?_).trans (key ⟨_, hmem⟩ e.symm)
        rw [Chains.push_push]
        exact hFD l r ρ (f ≫ joinIndex x.1 b) hmem i j d s
    by_cases hP : ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star
    · obtain ⟨h, hh, hv⟩ := hET x hx hP
      obtain ⟨h', hh', hv'⟩ := hET x' hx' fun k => hP _
      refine (hv _).trans (Eq.trans ?_ (hv' s).symm)
      rw [Chains.push_push]
      have he : f ≫ h = h' := by
        ext k : 3
        exact (congrArg (fun y : ComposableArrows _ r => (y.obj (f.toOrderHom k)).2) hh).symm.trans
          (congrArg (fun y : ComposableArrows _ l => (y.obj k).2) hh')
      subst he
      rfl
    obtain ⟨b, ρ, hb, hρ, hv⟩ := hED x hx hP
    by_cases hP' : ∀ k, ((x'.1 : ComposableArrows _ l).obj k).1 = .star
    · obtain ⟨h', hh', hv'⟩ := hET x' hx' hP'
      refine (hv _).trans (Eq.trans ?_ ((hv' s).trans (hT r ρ _ _ d _).symm).symm)
      rw [Chains.push_push, Chains.push_push]
      have he : f ≫ joinIndex x.1 b = h' ≫ levelsIncl n r := by
        ext k : 3
        have hk : f.toOrderHom k < b := (hb _).1 (hP' k)
        refine Fin.ext ((congrArg Fin.val (if_pos hk)).trans ?_)
        exact congrArg (fun y : ComposableArrows _ l => (y.obj k).2.val) hh'
      exact congrArg (fun φ => diagramValue (D r ρ) (Chains.push (vertexMap φ) s)) he
    · obtain ⟨b', ρ', hb', hρ', hv'⟩ := hED x' hx' hP'
      let g : ⦋l⦌ ⟶ ⦋r⦌ := raiseTo b' ≫ f
      have hg : ∀ k, ¬ g.toOrderHom k < b := fun k hk =>
        absurd ((hb' (max k b')).1 ((hb _).2 hk)) (not_lt.2 (le_max_right k b'))
      have hρ'' : ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor = ρ' := by
        have hinj : Function.Injective ((inclMap Q).app (op ⦋l⦌)) :=
          (mono_iff_injective _).1 inferInstance
        refine hinj (Eq.trans ?_ hρ'.symm)
        have hgb : g ≫ raiseTo b = g := by
          ext k : 3
          exact max_eq_left (not_lt.1 (hg k))
        refine (congrArg (fun y : ComposableArrows (WithInitial Q) r =>
          y.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) hρ).trans ?_
        refine (whiskerLeft_comp_fst (x.1 : ComposableArrows _ r) (raiseTo b) g).trans ?_
        refine (congrArg (fun φ : ⦋l⦌ ⟶ ⦋r⦌ => (x.1 : ComposableArrows _ r).whiskerLeft
          (SimplexCategory.toCat.map φ).toFunctor ⋙ CategoryTheory.Prod.fst _ _) hgb).trans ?_
        exact congrArg (fun y : ComposableArrows _ l => y ⋙ CategoryTheory.Prod.fst _ _)
          (whiskerLeft_whiskerLeft_toCat (x.1 : ComposableArrows _ r) f (raiseTo b')).symm
      subst hρ''
      refine (hv _).trans (Eq.trans ?_ ((hv' s).trans (hD l r g ρ _ _ d _).symm).symm)
      rw [Chains.push_push, Chains.push_push]
      have he : f ≫ joinIndex x.1 b = joinIndex x'.1 b' ≫ joinMap n g := by
        ext k : 3
        refine Fin.ext ?_
        by_cases hk : k < b'
        · have hfk : f.toOrderHom k < b := (hb _).1 ((hb' k).2 hk)
          have h₂ : ((joinIndex x'.1 b').toOrderHom k).val =
              ((x'.1 : ComposableArrows _ l).obj k).2.val := congrArg Fin.val (if_pos hk)
          refine (congrArg Fin.val (if_pos hfk)).trans (Eq.symm ?_)
          refine (congrArg Fin.val (dif_pos ?_)).trans h₂
          rw [h₂]
          exact Nat.lt_succ_iff.1 (Fin.isLt _)
        · have hfk : ¬ f.toOrderHom k < b := fun h => hk ((hb' k).1 ((hb _).2 h))
          have h₂ : ((joinIndex x'.1 b').toOrderHom k).val = n + 2 + k.val :=
            congrArg Fin.val (if_neg hk)
          refine (congrArg Fin.val (if_neg hfk)).trans (Eq.symm ?_)
          refine (congrArg Fin.val (dif_neg (by rw [h₂]; omega))).trans ?_
          refine congrArg (fun i : Fin (r + 1) => n + 2 + i.val) ?_
          refine (congrArg g.toOrderHom (Fin.ext (?_ : _ = k.val))).trans
            (congrArg f.toOrderHom (max_eq_left (not_lt.1 hk)))
          change ((joinIndex x'.1 b').toOrderHom k).val - (n + 2) = k.val
          omega
      exact congrArg (fun φ => diagramValue (D r ρ) (Chains.push (vertexMap φ) s)) he
  refine ⟨{ app := fun x => (E x).app
            app_map := fun x => (E x).app_map
            app_id := fun x => (E x).app_id
            app_comp := fun x => (E x).app_comp
            app_face := fun f x i j d s => ?_ },
    fun r x hx i j d s => hEF x hx s, fun r x i j d s => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (hnat f x s)).2)).2
  · by_cases hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)
    · exact Or.inl ⟨hx, hEF x hx s⟩
    by_cases hP : ∀ k, ((x.1 : ComposableArrows _ r).obj k).1 = .star
    · obtain ⟨h, hh, hv⟩ := hET x hx hP
      exact Or.inr (Or.inl ⟨h, hh, hv s⟩)
    · obtain ⟨b, ρ, hb, hρ, hv⟩ := hED x hx hP
      exact Or.inr (Or.inr ⟨r, ρ, _, eq_joinChain_joinIndex x.1 x.2 b hb ρ hρ, hv s⟩)

end Glue

end InfinityCat.ConeCylinder
